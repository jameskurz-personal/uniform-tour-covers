module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# The Wagner graph has no uniform cut-avoiding matching law

Author: James Kurz (ORCID 0009-0005-1784-7675), Independent Researcher. Licence: CC BY 4.0.

The Wagner graph is the 8-cycle `0,1,...,7` with the four chords `{i, i+4}`. Its only nontrivial
4-edge cuts are `δ{0,1,4,5}` and `δ{1,2,5,6}`, and their edge sets are the two alternating perfect
matchings of the 8-cycle.

A perfect matching `M` *hits* a cut `C` in the Kaiser-Škrekovski sense when the 2-factor `E \ M`
contains an edge of `C`; it fails to do so exactly when `C ⊆ M`.

Main results.
* `uniform_law_mass`: a law on perfect matchings that uses every edge with probability `1/3` puts
  total probability at least `1/3` on the two cuts. This is sharp (`uniform_law_mass_sharp`).
* `no_uniform_law`: so no uniform law avoids both cuts.
* `chords_disjoint_from_cuts`: uniformity is needed. The matching formed by the four chords is
  disjoint from both cuts, and by `disjoint_from_cuts_iff` it is the only such matching.
-/

@[expose] public section

namespace CrownJewels.Wagner

open Finset

/-- The Wagner graph (Möbius ladder on 8 vertices): 8-cycle plus the four long chords. -/
def graph : SimpleGraph (Fin 8) where
  Adj u v := v = u + 1 ∨ u = v + 1 ∨ v = u + 4
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graph.Adj := fun u v => by unfold graph; infer_instance

/-- Edge labels: `0..7` are the rim edges `{i, i+1}`, and `8..11` are the chords `{i, i+4}`. -/
def ends : Fin 12 → Fin 8 × Fin 8 :=
  ![(0,1), (1,2), (2,3), (3,4), (4,5), (5,6), (6,7), (7,0), (0,4), (1,5), (2,6), (3,7)]

/-- The labels list each edge of the Wagner graph exactly once. -/
theorem ends_injective : Function.Injective fun e => s((ends e).1, (ends e).2) := by decide

theorem ends_image : (univ.image fun e => s((ends e).1, (ends e).2)) = graph.edgeFinset := by
  decide +kernel

/-- The edges with exactly one end in `S`. -/
def cut (S : Finset (Fin 8)) : Finset (Fin 12) :=
  univ.filter fun e => ¬ ((ends e).1 ∈ S ↔ (ends e).2 ∈ S)

/-- `M` meets every vertex exactly once. -/
def IsPerfectMatching (M : Finset (Fin 12)) : Prop :=
  ∀ v : Fin 8, (M.filter fun e => (ends e).1 = v ∨ (ends e).2 = v).card = 1

instance : DecidablePred IsPerfectMatching := fun M => by
  unfold IsPerfectMatching; infer_instance

/-- The four chords. -/
def chords : Finset (Fin 12) := {8, 9, 10, 11}

/-- The first nontrivial cut, `δ{0,1,4,5}`. -/
def C₁ : Finset (Fin 12) := cut {0, 1, 4, 5}

/-- The second nontrivial cut, `δ{1,2,5,6}`. -/
def C₂ : Finset (Fin 12) := cut {1, 2, 5, 6}

theorem C₁_eq : C₁ = {1, 3, 5, 7} := by decide +kernel
theorem C₂_eq : C₂ = {0, 2, 4, 6} := by decide +kernel

/-- The Wagner graph is cubic. -/
theorem cubic : ∀ v : Fin 8, (cut {v}).card = 3 := by decide +kernel

/-- The Wagner graph is 3-edge-connected. -/
theorem threeEdgeConnected :
    ∀ S : Finset (Fin 8), S.Nonempty → S ≠ univ → 3 ≤ (cut S).card := by decide +kernel

/-- The nontrivial 4-edge cuts are exactly `C₁` and `C₂`. (In a cubic graph a shore with two
vertices, or its complement, has a 4-edge cut whenever the two vertices are adjacent; those are the
trivial ones.) -/
theorem nontrivial_four_cuts : ∀ S : Finset (Fin 8), 3 ≤ S.card → S.card ≤ 5 →
    ((cut S).card = 4 ↔ S = {0, 1, 4, 5} ∨ S = {2, 3, 6, 7} ∨ S = {1, 2, 5, 6} ∨ S = {0, 3, 4, 7}) ∧
    ((cut S).card = 4 → cut S = C₁ ∨ cut S = C₂) := by decide +kernel

/-- Both cuts are themselves perfect matchings. -/
theorem cuts_are_matchings : IsPerfectMatching C₁ ∧ IsPerfectMatching C₂ := by decide +kernel

/-- The seven perfect matchings: the two cuts, the four chords, and four mixed matchings. -/
def matchings : Finset (Finset (Fin 12)) :=
  {{1, 3, 5, 7}, {0, 2, 4, 6}, {8, 9, 10, 11}, {8, 9, 2, 6}, {9, 10, 3, 7}, {10, 11, 4, 0},
    {11, 8, 5, 1}}

/-- Exactly one of three bits is set. -/
def One (a b c : Bool) : Prop := a.toNat + b.toNat + c.toNat = 1

instance (a b c : Bool) : Decidable (One a b c) := by unfold One; infer_instance

/-- The case analysis behind the classification, one vertex at a time. -/
theorem classify : ∀ b0 b7 b8 : Bool, One b0 b7 b8 → ∀ b1 b9, One b0 b1 b9 →
    ∀ b2 b10, One b1 b2 b10 → ∀ b3 b11, One b2 b3 b11 → ∀ b4, One b3 b4 b8 →
    ∀ b5, One b4 b5 b9 → ∀ b6, One b5 b6 b10 → One b6 b7 b11 →
    (univ.filter fun i => ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] i = true)
      ∈ matchings := by decide +kernel

theorem IsPerfectMatching.one {M : Finset (Fin 12)} (hM : IsPerfectMatching M) (v : Fin 8)
    {a b c : Fin 12} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hv : ∀ e, ((ends e).1 = v ∨ (ends e).2 = v) ↔ (e = a ∨ e = b ∨ e = c)) :
    One (decide (a ∈ M)) (decide (b ∈ M)) (decide (c ∈ M)) := by
  have h1 := hM v
  have h2 : (M.filter fun e => (ends e).1 = v ∨ (ends e).2 = v)
      = ({a, b, c} : Finset (Fin 12)).filter (· ∈ M) := by
    ext e; simp only [mem_filter, hv, mem_insert, mem_singleton]; tauto
  rw [h2, card_filter, sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]),
    sum_singleton] at h1
  unfold One
  by_cases p : a ∈ M <;> by_cases q : b ∈ M <;> by_cases r : c ∈ M <;> simp [p, q, r] at h1 ⊢

/-- Classification of the perfect matchings of the Wagner graph. -/
theorem isPerfectMatching_iff (M : Finset (Fin 12)) : IsPerfectMatching M ↔ M ∈ matchings := by
  constructor
  · intro hM
    have h := classify _ _ _ (hM.one 0 (a := 0) (b := 7) (c := 8) (by decide) (by decide)
      (by decide) (by decide)) _ _ (hM.one 1 (a := 0) (b := 1) (c := 9) (by decide) (by decide)
      (by decide) (by decide)) _ _ (hM.one 2 (a := 1) (b := 2) (c := 10) (by decide) (by decide)
      (by decide) (by decide)) _ _ (hM.one 3 (a := 2) (b := 3) (c := 11) (by decide) (by decide)
      (by decide) (by decide)) _ (hM.one 4 (a := 3) (b := 4) (c := 8) (by decide) (by decide)
      (by decide) (by decide)) _ (hM.one 5 (a := 4) (b := 5) (c := 9) (by decide) (by decide)
      (by decide) (by decide)) _ (hM.one 6 (a := 5) (b := 6) (c := 10) (by decide) (by decide)
      (by decide) (by decide)) (hM.one 7 (a := 6) (b := 7) (c := 11) (by decide) (by decide)
      (by decide) (by decide))
    convert h using 1
    ext i
    fin_cases i <;> simp
  · exact filter_eq_self.1 (by decide +kernel : matchings.filter IsPerfectMatching = matchings) M

/-- The Wagner graph has exactly seven perfect matchings. -/
theorem card_perfectMatchings : (univ.filter IsPerfectMatching).card = 7 := by
  have : univ.filter IsPerfectMatching = matchings := by
    ext M; simp [isPerfectMatching_iff]
  rw [this]; decide +kernel

/-- Every perfect matching other than the two cuts uses at least two chords. -/
theorem two_le_chords (M : Finset (Fin 12)) (hM : IsPerfectMatching M) :
    M = C₁ ∨ M = C₂ ∨ 2 ≤ (M ∩ chords).card := by
  rw [isPerfectMatching_iff] at hM
  exact filter_eq_self.1 (by decide +kernel : matchings.filter (fun M =>
    M = C₁ ∨ M = C₂ ∨ 2 ≤ (M ∩ chords).card) = matchings) M hM

/-- A perfect matching contains one of the two cuts exactly when it equals it. -/
theorem contains_cut_iff (M : Finset (Fin 12)) (hM : IsPerfectMatching M) :
    (C₁ ⊆ M ↔ M = C₁) ∧ (C₂ ⊆ M ↔ M = C₂) := by
  rw [isPerfectMatching_iff] at hM
  exact filter_eq_self.1 (by decide +kernel : matchings.filter (fun M =>
    (C₁ ⊆ M ↔ M = C₁) ∧ (C₂ ⊆ M ↔ M = C₂)) = matchings) M hM

/-- The four chords form a perfect matching that is disjoint from both nontrivial 4-edge cuts. So
the obstruction below is about uniform laws, not about single matchings. -/
theorem chords_disjoint_from_cuts : IsPerfectMatching chords ∧ Disjoint chords (C₁ ∪ C₂) := by
  decide +kernel

/-- The chord matching is the only perfect matching disjoint from both cuts. -/
theorem disjoint_from_cuts_iff (M : Finset (Fin 12)) (hM : IsPerfectMatching M) :
    Disjoint M (C₁ ∪ C₂) ↔ M = chords := by
  rw [isPerfectMatching_iff] at hM
  exact filter_eq_self.1 (by decide +kernel : matchings.filter (fun M =>
    Disjoint M (C₁ ∪ C₂) ↔ M = chords) = matchings) M hM

/-- A probability law on the perfect matchings of the Wagner graph. -/
structure MatchingLaw where
  w : Finset (Fin 12) → ℝ
  nonneg : ∀ M, 0 ≤ w M
  sum_one : ∑ M, w M = 1
  supp : ∀ M, w M ≠ 0 → IsPerfectMatching M

/-- The probability that the matching has property `P`. -/
noncomputable def MatchingLaw.prob (μ : MatchingLaw) (P : Finset (Fin 12) → Prop)
    [DecidablePred P] : ℝ := ∑ M, if P M then μ.w M else 0

/-- Every edge is used with probability `1/3`. -/
def MatchingLaw.IsUniform (μ : MatchingLaw) : Prop := ∀ e, μ.prob (fun M => e ∈ M) = 1 / 3

/-- Quantitative obstruction: a uniform law contains one of the two cuts with probability at least
`1/3`. -/
theorem uniform_law_mass (μ : MatchingLaw) (hμ : μ.IsUniform) :
    1 / 3 ≤ μ.prob (fun M => C₁ ⊆ M ∨ C₂ ⊆ M) := by
  have h1 : ∑ e ∈ chords, μ.prob (fun M => e ∈ M) = 4 / 3 := by
    rw [Finset.sum_congr rfl fun e _ => hμ e]
    simp [show chords.card = 4 from by decide]; norm_num
  have h2 : ∑ e ∈ chords, μ.prob (fun M => e ∈ M)
      = ∑ M, ((M ∩ chords).card : ℝ) * μ.w M := by
    unfold MatchingLaw.prob
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
      Finset.inter_comm]
  have h3 : ∑ M, (2 * μ.w M - 2 * (if C₁ ⊆ M ∨ C₂ ⊆ M then μ.w M else 0))
      ≤ ∑ M, ((M ∩ chords).card : ℝ) * μ.w M := by
    refine Finset.sum_le_sum fun M _ => ?_
    have h0 := μ.nonneg M
    by_cases hw : μ.w M = 0
    · simp [hw]
    have hM := μ.supp M hw
    split_ifs with hc
    · have : (0 : ℝ) ≤ ((M ∩ chords).card : ℝ) * μ.w M := by positivity
      linarith
    · have h := contains_cut_iff M hM
      rcases two_le_chords M hM with h' | h' | h'
      · exact absurd (Or.inl (h.1.2 h')) hc
      · exact absurd (Or.inr (h.2.2 h')) hc
      · have : (2 : ℝ) ≤ ((M ∩ chords).card : ℝ) := by exact_mod_cast h'
        nlinarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, μ.sum_one, ← h2, h1] at h3
  unfold MatchingLaw.prob
  linarith

/-- **No uniform cut-avoiding law on the Wagner graph.** There is no probability law on perfect
matchings that uses every edge with probability `1/3` and whose 2-factors `E \ M` always meet both
nontrivial 4-edge cuts. -/
theorem no_uniform_law : ¬ ∃ μ : MatchingLaw, μ.IsUniform ∧
    ∀ M, μ.w M ≠ 0 → ((univ \ M) ∩ C₁).Nonempty ∧ ((univ \ M) ∩ C₂).Nonempty := by
  rintro ⟨μ, hμ, h⟩
  have h1 := uniform_law_mass μ hμ
  have h2 : μ.prob (fun M => C₁ ⊆ M ∨ C₂ ⊆ M) = 0 := by
    refine Finset.sum_eq_zero fun M _ => ?_
    split_ifs with hc
    · by_contra hw
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h M hw
      simp only [mem_inter, mem_sdiff, mem_univ, true_and] at ha hb
      exact hc.elim (fun hc => ha.1 (hc ha.2)) (fun hc => hb.1 (hc hb.2))
    · rfl
  linarith

/-- In particular no uniform law is supported on matchings disjoint from both cuts. -/
theorem no_uniform_law_disjoint : ¬ ∃ μ : MatchingLaw, μ.IsUniform ∧
    ∀ M, μ.w M ≠ 0 → Disjoint M (C₁ ∪ C₂) := by
  rintro ⟨μ, hμ, h⟩
  have h1 := hμ 0
  have h2 : μ.prob (fun M => (0 : Fin 12) ∈ M) = 0 := by
    refine Finset.sum_eq_zero fun M _ => ?_
    split_ifs with hc
    · by_contra hw
      exact Finset.disjoint_left.1 (h M hw) hc (by decide +kernel)
    · rfl
  linarith

/-- The six matchings of the extremal uniform law: both cuts and the four mixed matchings. -/
def extremal : Finset (Finset (Fin 12)) :=
  {{1, 3, 5, 7}, {0, 2, 4, 6}, {8, 9, 2, 6}, {9, 10, 3, 7}, {10, 11, 4, 0}, {11, 8, 5, 1}}

/-- The bound `1/3` is attained. -/
theorem uniform_law_mass_sharp : ∃ μ : MatchingLaw, μ.IsUniform ∧
    μ.prob (fun M => C₁ ⊆ M ∨ C₂ ⊆ M) = 1 / 3 := by
  have key : ∀ (P : Finset (Fin 12) → Prop) [DecidablePred P],
      (∑ M, if P M then (if M ∈ extremal then (1 / 6 : ℝ) else 0) else 0)
        = (extremal.filter P).card / 6 := by
    intro P _
    rw [Finset.sum_congr rfl fun M _ => (ite_and (P M) (M ∈ extremal) (1 / 6 : ℝ) 0).symm,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (univ.filter fun M => P M ∧ M ∈ extremal) = extremal.filter P := by
      ext M; simp [and_comm]
    rw [this]; ring
  refine ⟨⟨fun M => if M ∈ extremal then 1 / 6 else 0, fun M => by split_ifs <;> norm_num, ?_, ?_⟩,
    fun e => ?_, ?_⟩
  · have := key (fun _ => True)
    simp only [ite_true] at this
    rw [this, show (extremal.filter fun _ => True).card = 6 from by decide +kernel]; norm_num
  · intro M hM
    have hM : M ∈ extremal := by by_contra h; simp [h] at hM
    exact filter_eq_self.1 (by decide +kernel : extremal.filter IsPerfectMatching = extremal) M hM
  · refine (key (fun M => e ∈ M)).trans ?_
    rw [show (extremal.filter fun M => e ∈ M).card = 2 from by revert e; decide +kernel]; norm_num
  · refine (key (fun M => C₁ ⊆ M ∨ C₂ ⊆ M)).trans ?_
    rw [show (extremal.filter fun M => C₁ ⊆ M ∨ C₂ ⊆ M).card = 2 from by decide +kernel]; norm_num

end CrownJewels.Wagner
