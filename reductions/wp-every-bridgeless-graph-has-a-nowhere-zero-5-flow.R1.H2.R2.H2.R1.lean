import OMAReductions.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2

-- Reduction wp-every-bridgeless-graph-has-a-nowhere-zero-5-flow.R1.H2.R2.H2.R1 of step wp-every-bridgeless-graph-has-a-nowhere-zero-5-flow.R1.H2.R2.H2
-- Credit: @winsid96

/-!
# Five-flows from integer vertex labels

Write t(S) for the sum of labels on S, m(S) for its number of internal
edges and b(S) for its edge boundary size. The inequality in H1 says
5(t(S) - m(S)) ≥ b(S). It only has to be checked on connected sets.
Since t(V) is the edge count, applying the inequality on the complement
also gives 5(t(S) - m(S)) ≤ 4b(S).

This is the balanced valuation criterion of Jaeger at k = 5, expressed
without choosing an orientation. See arXiv:1306.5645, Theorem 2.4.
The lemma labels_of_flow proves necessity, without any connectivity
assumption. H2 is the prescribed degree orientation theorem in the
form of assigning each edge copy to an endpoint. See Schrijver,
Combinatorial Optimization, Corollary 61.1a, taking complements.

For sufficiency allocate one copy with totals t and then three copies
with totals 5t - degree. Subtract the adjacency indicator and the second
allocation from five times the first. The result has zero row sums,
is antisymmetric, and has magnitude between one and four on each edge.
-/

namespace OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2_H2_R1

open SimpleGraph Finset
open scoped Classical

/-- An integer label per vertex, with a lower bound tested only on
vertex sets admitting no nontrivial partition without a crossing edge. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ G.IsEdgeConnected 4 → ¬ G.Connected →
    (¬ ∃ A : Fin 3 → V → V → Bool,
      (∀ i u v, A i u v = true → G.Adj u v ∧ A i v u = false) ∧
      (∀ i u, (∑ v, (if A i u v = true then 1 else 0 : ℤ)) =
        ∑ v, (if A i v u = true then 1 else 0 : ℤ)) ∧
      (∀ u v, G.Adj u v → ∃ i, A i u v = true ∨ A i v u = true) ∧
      (∀ u v, A 0 u v = true → A 1 v u = true →
        A 2 u v = false → A 2 v u = false → False) ∧
      (∀ u v, A 0 u v = true → A 1 u v = true → A 2 v u = true → False)) →
    ∃ t : V → ℤ,
      let a := fun u v => if G.Adj u v then (1 : ℤ) else 0
      let d := fun u => ∑ v, a u v
      2 * (∑ u, t u) = ∑ u, d u ∧
      ∀ S : Finset V,
        (∀ U W : Finset V, S = U ∪ W → Disjoint U W → U.Nonempty → W.Nonempty →
          ∃ u ∈ U, ∃ w ∈ W, G.Adj u w) →
        3 * (∑ u ∈ S, ∑ v ∈ S, a u v) ≤ 2 * (∑ u ∈ S, (5 * t u - d u))

/-- Prescribed endpoint totals for finitely many pairs with multiplicities.
Each of the c u v copies of (u,v) goes to one of its two endpoints. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (c : V → V → ℤ) (t : V → ℤ),
    (∀ u v, 0 ≤ c u v) → (∀ u, c u u = 0) →
    (∑ u, ∑ v, c u v) = ∑ u, t u →
    (∀ S : Finset V, (∑ u ∈ S, ∑ v ∈ S, c u v) ≤ ∑ u ∈ S, t u) →
    ∃ x : V → V → ℤ, (∀ u v, 0 ≤ x u v) ∧
      (∀ u v, x u v + x v u = c u v + c v u) ∧ (∀ u, ∑ v, x u v = t u)

section

/-- The inequality adds across a partition with no crossing edge. -/
lemma all_shores {V : Type} (G : SimpleGraph V) (a : V → V → ℤ) (z : V → ℤ)
    (off : ∀ u v, ¬ G.Adj u v → a u v = 0)
    (check : ∀ S : Finset V,
      (∀ U W : Finset V, S = U ∪ W → Disjoint U W → U.Nonempty → W.Nonempty →
        ∃ u ∈ U, ∃ w ∈ W, G.Adj u w) →
      3 * (∑ u ∈ S, ∑ v ∈ S, a u v) ≤ 2 * (∑ u ∈ S, z u)) :
    ∀ S : Finset V, 3 * (∑ u ∈ S, ∑ v ∈ S, a u v) ≤ 2 * (∑ u ∈ S, z u) := by
  classical
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases gap : ∃ U W : Finset V, S = U ∪ W ∧ Disjoint U W ∧ U.Nonempty ∧ W.Nonempty ∧
        ∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u w
    · obtain ⟨U, W, rfl, dis, hU, hW, cut⟩ := gap
      obtain ⟨u, hu⟩ := hU
      obtain ⟨w, hw⟩ := hW
      have h1 := ih U ⟨subset_union_left, fun h =>
        disjoint_left.mp dis (h (mem_union_right _ hw)) hw⟩
      have h2 := ih W ⟨subset_union_right, fun h =>
        disjoint_left.mp dis hu (h (mem_union_left _ hu))⟩
      have split : (∑ i ∈ U ∪ W, ∑ j ∈ U ∪ W, a i j) =
          (∑ i ∈ U, ∑ j ∈ U, a i j) + ∑ i ∈ W, ∑ j ∈ W, a i j := by
        rw [sum_union dis]
        congr 1
        · refine sum_congr rfl fun i hi => ?_
          rw [sum_union dis, sum_eq_zero (s := W) (fun j hj => off i j (cut i hi j hj)),
            add_zero]
        · refine sum_congr rfl fun j hj => ?_
          rw [sum_union dis, sum_eq_zero (s := U)
            (fun i hi => off j i (fun e => cut i hi j hj e.symm)), zero_add]
      rw [split, sum_union dis]
      omega
    · apply check S
      intro U W eq dis hU hW
      by_contra no
      exact gap ⟨U, W, eq, dis, hU, hW, fun u hu w hw e => no ⟨u, hu, w, hw, e⟩⟩

end

section

/-- Store each undirected edge only once, using an arbitrary numbering. -/
lemma halves {V : Type} [Fintype V] (a : V → V → ℤ)
    (sym : ∀ u v, a v u = a u v) (diag : ∀ u, a u u = 0) (pos : ∀ u v, 0 ≤ a u v) :
    ∃ c : V → V → ℤ, (∀ u v, 0 ≤ c u v) ∧ (∀ u, c u u = 0) ∧
      (∀ u v, c u v + c v u = a u v) ∧
      ∀ S : Finset V, (∑ u ∈ S, ∑ v ∈ S, a u v) = 2 * ∑ u ∈ S, ∑ v ∈ S, c u v := by
  let i := Fintype.equivFin V
  let c := fun u v => if i u < i v then a u v else 0
  have pair : ∀ u v, c u v + c v u = a u v := by
    intro u v
    rcases lt_trichotomy (i u) (i v) with h|h|h
    · simp [c, h, not_lt_of_ge h.le]
    · have := i.injective h
      subst v
      simp [c, diag]
    · simp [c, h, not_lt_of_ge h.le, sym u v]
  refine ⟨c, fun u v => ?_, fun u => by simp [c], pair, ?_⟩
  · unfold c
    split
    · exact pos u v
    · exact le_rfl
  · intro S
    simp only [← pair, sum_add_distrib, two_mul]
    congr 1
    exact sum_comm

end

section

/-- Necessity of the label inequalities. Direct edges by positive flow.
The complementary amounts 5x - 1 - f on edges are nonnegative and sum
to three on each pair. -/
lemma labels_of_flow {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → V → ℤ)
    (anti : ∀ u v, f v u = -f u v)
    (off : ∀ u v, ¬ G.Adj u v → f u v = 0)
    (nz : ∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5)
    (bal : ∀ u, ∑ v, f u v = 0) :
    ∃ t : V → ℤ,
      let a := fun u v => if G.Adj u v then (1 : ℤ) else 0
      let d := fun u => ∑ v, a u v
      2 * (∑ u, t u) = ∑ u, d u ∧
      ∀ S : Finset V, 3 * (∑ u ∈ S, ∑ v ∈ S, a u v) ≤
        2 * (∑ u ∈ S, (5 * t u - d u)) := by
  classical
  let a := fun u v => if G.Adj u v then (1 : ℤ) else 0
  let x := fun u v => if 0 < f u v then (1 : ℤ) else 0
  let y := fun u v => 5 * x u v - a u v - f u v
  have pair (u v : V) : x u v + x v u = a u v := by
    simp only [x, a, anti u v]
    by_cases h : G.Adj u v
    · have hne := abs_pos.mp (nz u v h).1
      rw [if_pos h]
      split_ifs <;> omega
    · simp [h, off u v h]
  have nonneg (u v : V) : 0 ≤ y u v := by
    simp only [y, x, a]
    by_cases h : G.Adj u v
    · obtain ⟨hp, hl⟩ := nz u v h
      rw [abs_pos] at hp
      rw [abs_lt] at hl
      rw [if_pos h]
      split <;> omega
    · simp [h, off u v h]
  have tri (u v : V) : y u v + y v u = 3 * a u v := by
    have rev : a v u = a u v := by unfold a; rw [G.adj_comm]
    simp only [y, rev, anti u v]
    have := pair u v
    omega
  have double (g : V → V → ℤ) (S : Finset V) :
      (∑ u ∈ S, ∑ v ∈ S, (g u v + g v u)) = 2 * (∑ u ∈ S, ∑ v ∈ S, g u v) := by
    simp only [sum_add_distrib, two_mul]
    congr 1
    exact sum_comm
  refine ⟨fun u => ∑ v, x u v, ?_⟩
  dsimp only
  constructor
  · simpa only [pair, a] using (double x univ).symm
  · intro S
    have h := double y S
    simp only [tri, ← mul_sum] at h
    have row (u : V) : (∑ v, y u v) = 5 * (∑ v, x u v) - ∑ v, a u v := by
      simp only [y, sum_sub_distrib, ← mul_sum, bal, sub_zero]
    change 3 * (∑ u ∈ S, ∑ v ∈ S, a u v) ≤
      2 * (∑ u ∈ S, (5 * (∑ v, x u v) - ∑ v, a u v))
    rw [h]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) (by decide)
    rw [← row]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun v _ _ => nonneg u v

end

theorem main : H1 → H2 → OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2.H2 := by
  classical
  intro label allocate V inst G hb h4 hd ht
  obtain ⟨t, total, connected⟩ := label V G hb h4 hd ht
  let a := fun u v => if G.Adj u v then (1 : ℤ) else 0
  let d := fun u => ∑ v, a u v
  let z := fun u => 5 * t u - d u
  change 2 * (∑ u, t u) = ∑ u, d u at total
  have pos (u v : V) : 0 ≤ a u v := by unfold a; split <;> norm_num
  have sym (u v : V) : a v u = a u v := by
    unfold a
    rw [G.adj_comm]
  obtain ⟨c, cn, cd, cp, twice⟩ := halves a sym (fun u => by simp [a]) pos
  have all := all_shores G a z (fun u v h => by simp [a, h]) connected
  have count : (∑ u, ∑ v, c u v) = ∑ u, t u := by
    have m := twice univ
    change (∑ u, d u) = 2 * (∑ u, ∑ v, c u v) at m
    omega
  -- One copy per edge. Degree sums include each internal edge twice.
  have one : ∀ S : Finset V, (∑ u ∈ S, ∑ v ∈ S, c u v) ≤ ∑ u ∈ S, t u := by
    intro S
    have h := all S
    have sub : (∑ u ∈ S, ∑ v ∈ S, a u v) ≤ ∑ u ∈ S, d u := by
      refine sum_le_sum fun u _ => ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun v _ _ => pos u v
    simp only [z, sum_sub_distrib, ← mul_sum] at h
    have m := twice S
    omega
  obtain ⟨x, xn, xp, xr⟩ := allocate V c t cn cd count one
  -- Three copies per edge, with the new demand 5t - degree.
  have thr : (∑ u, ∑ v, 3 * c u v) = ∑ u, z u := by
    simp only [z, sum_sub_distrib, ← mul_sum]
    omega
  have three : ∀ S : Finset V, (∑ u ∈ S, ∑ v ∈ S, 3 * c u v) ≤ ∑ u ∈ S, z u := by
    intro S
    simp only [← mul_sum]
    have h := all S
    have m := twice S
    omega
  obtain ⟨y, yn, yp, yr⟩ := allocate V (fun u v => 3 * c u v) z
    (fun u v => mul_nonneg (by decide) (cn u v)) (fun u => by simp [cd]) thr three
  have first (u v : V) : x u v + x v u = a u v := (xp u v).trans (cp u v)
  have second (u v : V) : y u v + y v u = 3 * a u v := by
    rw [yp, ← mul_add, cp]
  refine ⟨fun u v => 5 * x u v - a u v - y u v, ?_, ?_, ?_, ?_⟩
  · intro u v
    dsimp only
    rw [sym u v]
    have := first u v
    have := second u v
    omega
  · intro u v huv
    dsimp only
    have ax : a u v = 0 := if_neg huv
    have := first u v
    have := second u v
    have := xn u v
    have := xn v u
    have := yn u v
    have := yn v u
    omega
  · intro u v huv
    dsimp only
    have ax : a u v = 1 := if_pos huv
    have := first u v
    have := second u v
    have := xn u v
    have := xn v u
    have := yn u v
    have := yn v u
    rw [abs_pos, abs_lt]
    omega
  · intro u
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, xr, yr]
    change z u - z u = 0
    exact sub_self _

end OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2_H2_R1
