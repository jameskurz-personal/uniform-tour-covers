#!/usr/bin/env python3
"""Replay the tour and matching certificates with exact integer and rational arithmetic."""

import gzip
import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from multiprocessing import Pool
from pathlib import Path

if sys.version_info < (3, 10) or not __debug__:
    raise SystemExit("Use Python 3.10 or later with assertions enabled.")


def graph6(s):
    """Single-byte graph order. Edge indices follow graph6 upper-triangle order."""
    n = ord(s[0]) - 63
    bits = "".join(f"{ord(c) - 63:06b}" for c in s[1:])
    pairs = [(u, v) for v in range(n) for u in range(v)]
    assert 0 < n <= 62 and len(bits) == 6 * ((len(pairs) + 5) // 6)
    assert "1" not in bits[len(pairs):]
    return n, [e for e, b in zip(pairs, bits) if b == "1"]


def adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v and v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
    return adj


def cubic(n, edges):
    adj = adjacency(n, edges)
    assert all(len(row) == 3 for row in adj)
    color, stack, bip = {0: 0}, [0], True
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in color:
                color[v] = 1 - color[u]
                stack.append(v)
            elif color[v] == color[u]:
                bip = False
    assert len(color) == n
    return bip


def subsets(n, edges):
    """Gray-code traversal of the shores omitting the last vertex."""
    masks = [sum(1 << v for v in row) for row in adjacency(n, edges)]
    shore = size = 0
    for g in range(1, 1 << (n - 1)):
        bit = g & -g
        delta = 3 - 2 * (masks[bit.bit_length() - 1] & shore).bit_count()
        size += -delta if bit & shore else delta
        shore ^= bit
        yield shore, size


def boundary(s, edges):
    return frozenset(i for i, (u, v) in enumerate(edges) if (s >> u ^ s >> v) & 1)


def small_cuts(n, edges):
    """Enumerate all cuts of size up to four using the fundamental cycles.

    Label each edge by the set of fundamental cycles containing it.
    An edge set is a cut exactly when its labels have zero XOR. A tree
    edge contributes its descendant set to the XOR reconstructing a shore.
    """
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i))
        adj[v].append((u, i))
    order, parent = [0], {0: None}
    for u in order:
        for v, i in adj[u]:
            if v not in parent:
                order.append(v)
                parent[v] = u, i
    assert len(order) == n
    tree = {parent[v][1] for v in order[1:]}
    labels, shores = [0] * len(edges), [0] * len(edges)
    nodes, paths = [1 << i for i in range(n)], [0] * n
    for i, (u, v) in enumerate(edges):
        if i not in tree:
            labels[i] = 1 << i
            paths[u] ^= labels[i]
            paths[v] ^= labels[i]
    for v in reversed(order[1:]):
        u, i = parent[v]
        labels[i], shores[i] = paths[v], nodes[v]
        nodes[u] ^= nodes[v]
        paths[u] ^= paths[v]
    # Zero or repeated labels would give a bridge or a two-edge cut.
    singles = {x: i for i, x in enumerate(labels)}
    assert 0 not in singles and len(singles) == len(edges)
    pairs = defaultdict(list)
    for i, j in combinations(range(len(edges)), 2):
        key = labels[i] ^ labels[j]
        s = shores[i] ^ shores[j]
        if key in singles and j < singles[key]:
            yield s ^ shores[singles[key]], 3
        for a, b in pairs[key]:
            if b < i:
                yield s ^ shores[a] ^ shores[b], 4
        pairs[key].append((i, j))


def laminar(family):
    return all((s & t) in (0, s, t) for s, t in combinations(family, 2))


def classify(n, edges, exhaustive=False):
    three, four = [], []
    iterator = subsets if exhaustive else small_cuts
    for s, size in iterator(n, edges):
        assert size >= 3
        k = s.bit_count()
        if size == 3 and 1 < k < n - 1:
            three.append(s)
        if size == 4 and 4 <= k <= n - 4:
            four.append(s)
    return three, four


def factors(n, edges, three, four):
    """Split a three-cut. Relabel the retained vertices, then add the contracted vertex."""
    if not three:
        yield n, len(four), laminar(four)
        return
    for s in (three[0], three[0] ^ ((1 << n) - 1)):
        keep = [v for v in range(n) if s >> v & 1]
        idx = {v: i for i, v in enumerate(keep)}
        k = len(keep)
        part = [(idx.get(u, k), idx.get(v, k)) for u, v in edges if u in idx or v in idx]
        cubic(k + 1, part)
        yield from factors(k + 1, part, *classify(k + 1, part))


def matchings(n, edges):
    incident = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        incident[u].append((i, v))
        incident[v].append((i, u))

    def visit(unused):
        if not unused:
            yield frozenset()
            return
        u = min(unused)
        for i, v in incident[u]:
            if v in unused:
                for rest in visit(unused - {u, v}):
                    yield rest | {i}

    yield from visit(set(range(n)))


def check_tour(n, edges, mult):
    assert len(mult) == len(edges)
    degree, adj = [0] * n, [[] for _ in range(n)]
    for (u, v), k in zip(edges, mult):
        assert type(k) is int and k >= 0
        if k:
            degree[u] += k
            degree[v] += k
            adj[u].append(v)
            adj[v].append(u)
    assert all(d > 0 and d % 2 == 0 for d in degree)
    seen, stack = {0}, [0]
    while stack:
        for v in adj[stack.pop()]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    assert len(seen) == n


def law(n, edges, cuts, record, bip):
    m = len(edges)
    loads, marginals, total = [F(0)] * m, [F(0)] * m, F(0)
    tours = "tours" in record
    rows = record["tours"] if tours else ((p, [], w) for p, w in record["law"])
    for p, tree, weight in rows:
        w = F(weight)
        assert w > 0 and all(type(i) is int and 0 <= i < m for i in p + tree)
        assert sorted(x for i in p for x in edges[i]) == list(range(n))
        chosen = set(p)
        assert not any(c <= chosen for c in cuts)
        total += w
        for i in p:
            marginals[i] += w
        if tours:
            assert set(tree) <= chosen and len(tree) == len(set(tree))
            mult = [int(i not in chosen) for i in range(m)]
            for i in tree:
                mult[i] += 2
            check_tour(n, edges, mult)
            for i, k in enumerate(mult):
                if k:
                    loads[i] += k * w
    assert total == 1 and all(x == F(1, 3) for x in marginals)
    if tours:
        assert max(loads) <= (F(8, 9) if bip else F(14, 15))
        return max(loads)


def separator(n, edges, cuts, weights):
    w = list(map(F, weights))
    assert len(w) == len(edges)
    pm = list(matchings(n, edges))
    good = [p for p in pm if not any(c <= p for c in cuts)]
    optimum = max(sum(w[i] for i in p) for p in good)
    assert optimum < sum(w) / 3
    return len(pm), len(good), optimum, sum(w) / 3


def census(item):
    s, record = item
    n, edges = graph6(s)
    bip = cubic(n, edges)
    if record is None:
        assert any(d < 3 for _, d in subsets(n, edges))
        return None
    three, four = classify(n, edges, exhaustive=True)
    member = all(ok for _, _, ok in factors(n, edges, three, four))
    assert member == record["cls"] == ("tours" in record)
    assert not laminar(four) or (member and (n < 8 or not three))
    cuts = [boundary(t, edges) for t in four]
    assert sum(k in record for k in ("tours", "law", "dual")) == 1
    success = "dual" not in record
    if success:
        load = law(n, edges, cuts, record, bip)
    else:
        separator(n, edges, cuts, record["dual"])
        load = None
    return n, bip, laminar(four), member, success, load


def even_subgraphs(n, edges):
    """Decide each edge once, enforcing parity when a vertex loses its last edge."""
    last = [max(i for i, e in enumerate(edges) if v in e) for v in range(n)]

    def visit(i, odd, chosen):
        if i == len(edges):
            assert not odd
            yield chosen
            return
        u, v = edges[i]
        for take in (False, True):
            mask = odd ^ ((1 << u) | (1 << v)) if take else odd
            if any(last[x] == i and mask >> x & 1 for x in (u, v)):
                continue
            yield from visit(i + 1, mask, chosen + [i] if take else chosen)

    yield from visit(0, 0, [])


def minimum_extension(n, edges, y, z):
    """Contract the odd-multiplicity edges and double a cheapest connecting tree."""
    parent = list(range(n))

    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x

    value = sum(y[i] for i in z)
    for i in z:
        u, v = edges[i]
        parent[root(u)] = root(v)
    for i in sorted(range(len(edges)), key=y.__getitem__):
        a, b = map(root, edges[i])
        if a != b:
            parent[a] = b
            value += 2 * y[i]
    return value


def optimum(n, edges, record, suffix=""):
    m = len(edges)
    target, other = map(F, record["alpha" + suffix])
    assert target == other
    total, loads = F(0), [F(0)] * m
    for mult, weight in record["tours" + suffix]:
        check_tour(n, edges, mult)
        if suffix:
            assert Counter(x for e, k in zip(edges, mult) if k % 2 for x in e) == dict.fromkeys(range(n), 2)
        w = F(weight)
        assert w >= 0
        total += w
        loads = [a + w * k for a, k in zip(loads, mult)]
    assert total == 1 and max(loads) == target
    y = list(map(F, record["y" + suffix]))
    assert len(y) == m and min(y) >= 0 and sum(y) == 1
    if suffix:
        choices = [set(range(m)) - p for p in matchings(n, edges)]
    else:
        choices = list(even_subgraphs(n, edges))
        assert len(choices) == 1 << (m - n + 1)
    assert min(minimum_extension(n, edges, y, z) for z in choices) == target
    return target


def witness(s, record):
    n, edges = graph6(s)
    assert edges == list(map(tuple, record["E"])) and n == record["n"]
    three, four = classify(n, edges, exhaustive=True)
    assert not three and not laminar(four)
    cuts = [boundary(t, edges) for t in four]
    family = [frozenset(x) for x in record["min_family"]]
    assert set(family) <= set(cuts) and len(set(family)) == len(family)
    for fam, key in [(cuts, "w"), (family, "w_min_family")]:
        if key != "w" and set(family) == set(cuts):
            assert record["w"] == record["w_min_family"]
            continue
        count, valid, left, right = separator(n, edges, fam, record[key])
        print(s, len(fam), "cuts,", count, "matchings,", valid, "avoiding,", left, "<", right)
    # The printed separators, including the complete weight enumerator.
    distribution = Counter()
    hamiltonian = False
    for p in matchings(n, edges):
        if any(c <= p for c in cuts):
            continue
        distribution[sum(F(record["w"][i]) for i in p)] += 1
        if not hamiltonian:
            adj = adjacency(n, [e for i, e in enumerate(edges) if i not in p])
            seen, stack = {0}, [0]
            while stack:
                for v in adj[stack.pop()]:
                    if v not in seen:
                        seen.add(v)
                        stack.append(v)
            hamiltonian = len(seen) == n
    assert hamiltonian
    expected = {8: {-4: 1, 0: 4}, 14: {-5: 1, -3: 1, -2: 2, -1: 2, 1: 2, 2: 8}}
    assert distribution == expected[n]
    if n == 8:
        rim = (0, 3, 6, 1, 4, 7, 2, 5)
        for (a, b), w in zip(edges, record["w"]):
            gap = (rim.index(a) - rim.index(b)) % 8
            assert gap in (1, 4, 7) and int(w) == (-1 if gap == 4 else 1)
    print(s, "tour optimum", optimum(n, edges, record),
          "with odd edges forming a 2-factor", optimum(n, edges, record, "_2factor"))


def horton(n, edges, three, four, parts):
    assert n == 96 and len(three) == 3 and len(four) == 21
    assert sorted(parts) == [(6, 0, True)] + [(32, 1, True)] * 3
    adj = adjacency(n, edges)
    core = {93, 94, 95}
    for start in (0, 31, 62):
        block = set(range(start, start + 31))
        assert boundary(sum(1 << v for v in block), edges) in [boundary(s, edges) for s in three]
        ports = {v: next(iter(adj[v] & block)) for v in core}

        def path(u, end, remaining):
            if u == end:
                return not remaining
            return any(path(v, end, remaining - {v}) for v in adj[u] & remaining)

        exits = {(a, b) for a, b in combinations(sorted(core), 2)
                 if path(ports[a], ports[b], block - {ports[a]})}
        assert exits == {(93, 94), (94, 95)}
    print("Horton factors (order, four-cuts, laminar)", sorted(parts))
    print("All three blocks force an exit to vertex 94.")


def large(record):
    n, edges = record["n"], list(map(tuple, record["E"]))
    bip = cubic(n, edges)
    assert bip == record["bip"]
    three, four = classify(n, edges)
    parts = list(factors(n, edges, three, four))
    assert sorted(k for k, _, _ in parts) == record["factors"] and all(t[2] for t in parts)
    if record["name"] == "Horton96":
        horton(n, edges, three, four, parts)
    load = law(n, edges, [boundary(s, edges) for s in four], record, bip)
    print(record["name"], len(record["tours"]), "tours, maximum load", load)


def main(archive, directory, jobs=4):
    with gzip.open(archive, "rt", encoding="utf-8") as source:
        data = json.load(source)
    records = {r["g6"]: r for r in data["census"]}
    assert len(records) == len(data["census"]) == 3370
    assert set(data["witness"]) == {"GCrb`o", "M???FBObBCDOD_F??"}
    assert len(data["big"]) == 8 and data["big"][0]["name"] == "Horton96"
    items = []
    sizes = {4: 1, 6: 2, 8: 5, 10: 19, 12: 85, 14: 509, 16: 4060, 18: 149}
    for n, expected in sizes.items():
        name = ("b" if n == 18 else "c") + str(n) + ".g6"
        lines = (Path(directory) / name).read_text(encoding="ascii").splitlines()
        assert len(lines) == len(set(lines)) == expected
        for s in lines:
            assert ord(s[0]) - 63 == n
            if n == 18:
                assert cubic(*graph6(s))
            items.append((s, records.pop(s, None)))
    assert not records
    rows = defaultdict(list)
    failures = []
    with Pool(int(jobs)) as pool:
        for (s, _), row in zip(items, pool.imap(census, items, chunksize=8)):
            if row is None:
                continue
            n, bip, lam, member, success, load = row
            rows[n, bip].append((lam, member, success, not success, load))
            if bip and n <= 14 and not success:
                failures.append(s)
    assert failures == ["M???FBObBCDOD_F??"]
    print(" n bipartite total laminar class laws failures max_load")
    for (n, bip), group in sorted(rows.items()):
        *counts, loads = zip(*group)
        print(f"{n:2} {str(bip):>9} {len(group):5}", *(sum(col) for col in counts),
              max(filter(None, loads), default="-"))
    for record in data["big"]:
        large(record)
    for s, record in sorted(data["witness"].items()):
        witness(s, record)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main(*sys.argv[1:])
