# The Wagner graph has no uniform cut-avoiding matching law

A Lean 4 proof of the eight-vertex obstruction in Section 5.1 of the paper. The Wagner graph is an 8-cycle with its four long chords. It has two nontrivial four-edge cuts, and they cross.

| Theorem in `CrownJewels.Wagner` | Statement |
|---|---|
| `nontrivial_four_cuts` | The two cuts are the only nontrivial four-edge cuts. |
| `no_uniform_law` | No probability law on perfect matchings uses every edge with probability 1/3 and avoids containing either cut. |
| `uniform_law_mass` | A uniform law contains one of the two cuts with probability at least 1/3. |
| `uniform_law_mass_sharp` | The value 1/3 is attained. |
| `chords_disjoint_from_cuts` | The four chords form a perfect matching disjoint from both cuts. |

The last theorem shows why the word *uniform* matters. An avoiding matching exists, but no avoiding law can use all edges equally.

To check the proof, install [elan](https://github.com/leanprover/elan) and run these commands in this directory.

~~~sh
lake exe cache get
lake build
lake env leanchecker CrownJewels.Wagner
~~~

The versions of Lean (4.37.0) and Mathlib are pinned. The proof contains no `sorry` and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. It does not formalize the fourteen-vertex example, the theorems on tour covers or the claim that eight is the smallest possible order.
