# Uniform Tour Covers of Cubic Graphs and Laminar Four-Edge Cuts

Suppose you run deliveries on a road network and must commit to your routes before you know what each road will cost. No single route is safe, because its roads might turn out to be the expensive ones. A mix of routes can be. How good a guarantee can one mix give against **every** possible set of prices?

This paper gives an answer for a broad family of networks where three roads meet at every junction. We build a mix of round trips, each visiting every junction, that uses each road less than once on average:

- at most **14/15** times per road in general;
- at most **8/9** times per road if the junctions split into two groups and every road runs between the groups.

Once prices are known, the cheapest trip in the mix costs at most that fraction of the price of buying every road once. This holds for any prices, as long as none is negative, and the mix can be computed efficiently. The best earlier figures we know are 17/18 and 12/13. They cover more networks, because our family carries one extra condition, explained below.

[Read the paper (PDF)](paper/main.pdf) · [Zenodo DOI 10.5281/zenodo.25736463](https://doi.org/10.5281/zenodo.25736463) · [ORCID](https://orcid.org/0009-0005-1784-7675)

## How it works

Start with a set of loops that together visit every junction once. Then connect the loops by driving a few linking roads out and back. Those links are the extra cost, because each is paid for twice.

The saving comes from choosing the loops well. Our method leaves each road out of the loops exactly one third of the time. It also never leaves out all the roads of a narrow crossing at once, where a narrow crossing is a set of three or four roads whose closure would split the network. The loops are then joined by at least five roads across any divide, or six in the two-group case. With that many links to choose from, no single one has to be used often.

**The extra condition.** Closing any two roads must leave the network connected. After the network is split at its three-road crossings, the four-road crossings in each piece must be nested or separate, rather than overlapping. The technical word is *laminar*. The family contains infinitely many networks where no single loop visits every junction once. Those are the cases that matter here, because better bounds were already known when such a loop exists.

## Precise results

Let `G` be a 3-edge-connected cubic graph whose nontrivial 4-edge cuts are laminar within each factor of its 3-edge-cut decomposition.

- **Tour covers (Theorem U⁺).** `G` has a 14/15-uniform tour cover, and an 8/9-uniform one if it is bipartite. Both are computable in deterministic polynomial time.
- **Matching law (Theorem A2).** For any laminar family of 4-edge cuts with connected shores in a bridgeless cubic multigraph, a polynomial-time algorithm builds a probability law on perfect matchings that uses each edge with probability 1/3 and never contains a cut of the family. The theorem comes from the [companion monograph](https://github.com/jameskurz-personal/half-integral-tsp). This paper gives a new proof that treats all the cuts at once.
- **Hardness (Theorem H).** Finding the cheapest 2-factor that covers every 3- and 4-edge cut is NP-hard, even when the nontrivial 4-edge cuts are the boundaries of vertex-disjoint squares.
- **Limits.** Without laminarity a uniform law can fail. The smallest failures have 8 vertices (the Wagner graph) and, among bipartite graphs, 14. Matchings that avoid the cuts still exist there, but no mix of them uses every edge equally often. Both graphs have much better tour covers by other means, with exact optima 11/16 and 60/89.

The bound 8/9 was conjectured for all 3-edge-connected cubic graphs. A subsequent randomized construction ([`cubic-uniform-tour-covers`](https://github.com/jameskurz-personal/cubic-uniform-tour-covers), December 2026) proves the 8/9 bound for all of them, without the laminar-cut or bipartiteness hypotheses, and its version 2 includes a complete Lean 4 proof. [Raymond Roberts](https://github.com/RayVR/tsp-lean) gives a Lean proof of 8/9 for 3-edge-connected cubic bipartite graphs in which no two four-edge cuts, each contained in a perfect matching, cross. The construction in this paper is deterministic.

## Check the computations

You need Python 3.10 or later and nothing else. From the repository root, run:

~~~sh
shasum -a 256 -c SHA256SUMS
./verify_all.sh
~~~

The run takes under a minute on a recent laptop and ends with `ALL CHECKS PASSED`. Set `PYTHON` to choose an interpreter and `JOBS` to choose the number of worker processes.

The verifier uses exact arithmetic throughout. It checks:

- all **3,247** simple 3-edge-connected cubic graphs with at most 16 vertices, plus the 123 bipartite ones with 18. Each has either an explicit law or a proof that none exists;
- the exact optima for the two smallest failures;
- an explicit cover of Horton's 96-vertex graph, and that this graph has no Hamilton cycle.

The [certificate guide](verifiers/README.md) describes the file format and how to regenerate the graph lists with nauty.

The Wagner obstruction also has a [Lean 4 proof](lean/README.md). The other theorems are proved in the paper and have not been formalized.

## Contents

| Path | Contents |
|---|---|
| `paper/` | Article and LaTeX sources. To rebuild, run `tectonic main.tex` in this folder |
| `verifiers/` | Verifier, certificates and graph lists |
| `lean/` | Lean 4 proof of the Wagner obstruction |

## Related Papers

| Paper | Subject | Repository | Zenodo DOI |
|---|---|---|---|
| *Random Even Subgraphs and the Four-Thirds Conjecture for 2/3-Uniform Points* | Unconditional 8/9-uniform tour covers for 3-edge-connected cubic graphs and 11/8 degree-cut/path bounds | [`cubic-uniform-tour-covers`](https://github.com/jameskurz-personal/cubic-uniform-tour-covers) | [10.5281/zenodo.25826081](https://doi.org/10.5281/zenodo.25826081) |
| *Cycle-Space Couplings, Four-Cut Decompositions, and the Ten-Sevenths Barrier in Half-Integral TSP* | Half-integral TSP bounds of 677/468 in general, 87/61 for planar supports, and 7/5 for bipartite atoms | [`half-integral-cycle-space-tsp`](https://github.com/jameskurz-personal/half-integral-cycle-space-tsp) | [10.5281/zenodo.25826086](https://doi.org/10.5281/zenodo.25826086) |
| *Below Three-Halves for Half-Integral Weighted 2-Edge-Connected Spanning Subgraphs* | Networks that survive the loss of any one link | [`half-integral-2ecss`](https://github.com/jameskurz-personal/half-integral-2ecss) | [10.5281/zenodo.25736458](https://doi.org/10.5281/zenodo.25736458) |
| *Half-Integral Points of the Subtour Polytope: Rounding, Nested Minimum Cuts, and the Four-Thirds Conjecture* | Tours from half-integral solutions (`hexagon:2612.10617v2`) | [`half-integral-tsp`](https://github.com/jameskurz-personal/half-integral-tsp) | [10.5281/zenodo.25736459](https://doi.org/10.5281/zenodo.25736459) (concept [25729512](https://doi.org/10.5281/zenodo.25729512)) |
| *Explicit Rounding for Metric TSP on Subtour Points with a Cut Gap* | Tours from solutions with other fractions | [`gapped-subtour-rounding`](https://github.com/jameskurz-personal/gapped-subtour-rounding) | [10.5281/zenodo.25736461](https://doi.org/10.5281/zenodo.25736461) |

## About

James Kurz is an independent researcher ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675), [james.kurz@gmail.com](mailto:james.kurz@gmail.com)).

AI systems, working under the author's direction, developed and drafted most of the mathematical arguments, wrote the programs and prepared the text. The author chose the problem, decided what to present and takes full responsibility for the content. The paper has not had human peer review.

Paper and code are licensed under [CC BY 4.0](LICENSE). To cite this work, see [CITATION.cff](CITATION.cff).
