# Reading the certificates

The top level of `certificates.json.gz` has three entries. All vertex and edge indices start at zero. Rational numbers are integer or fraction strings. The verifier uses Python's `Fraction` and refuses to run with assertions disabled.

- **census** contains a graph6 string, a claimed class membership flag and one certificate per graph. Graph6 edge order is increasing larger endpoint, then increasing smaller endpoint. A `law` row gives the indices of a perfect matching and its probability. A `tours` row gives a perfect matching, the edges to double and the probability. Each edge outside the matching is used once. A `dual` vector assigns a price to each edge and strictly separates the target marginals from the avoiding matchings.
- **big** uses explicit edge lists in the stored order. The verifier recomputes the factor sizes and laminarity, then checks the matching and tour distributions. On the first graph it enumerates spanning paths between the attachment vertices in each of three blocks.
- **witness** contains the two counterexamples. The fields `w` and `w_min_family` separate the uniform vector for the full and selected cut families. A tour row here gives an edge multiplicity vector and a probability. The field `y` gives nonnegative prices of sum one. Minimizing the tour price over all possible odd-multiplicity edge sets checks the lower bound. The suffix `_2factor` restricts these sets to spanning 2-factors.

## Recreating the graph lists

The lists contain connected simple cubic graphs up to isomorphism. To compare them with independent output from nauty 2.9.3, run these commands in this directory with `geng` on the search path.

~~~sh
for n in 4 6 8 10 12 14 16; do
    geng -q -c -d3 -D3 "$n" | cmp - "graphs/c$n.g6"
done
geng -q -cb -d3 -D3 18 | cmp - graphs/b18.g6
~~~

The verifier checks the supplied list sizes and rejects duplicate encodings. It finds a cut of size below three in every graph omitted from the certificate file. Completeness up to isomorphism relies on the graph generator. The order-18 list is bipartite only.

## Direct invocation

~~~sh
python3 verify_theorem_u.py certificates.json.gz graphs 4
~~~

The final argument is the number of worker processes. Results are printed in input order. The `Law` count in the paper includes the laws extracted from tour lists.
