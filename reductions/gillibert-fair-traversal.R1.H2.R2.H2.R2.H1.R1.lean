import OMAReductions.R_gillibert_fair_traversal_R1_H2_R2_H2_R2

-- Reduction gillibert-fair-traversal.R1.H2.R2.H2.R2.H1.R1 of step gillibert-fair-traversal.R1.H2.R2.H2.R2.H1
-- Credit: @winsid96

/-!
# A normalizer test for fair traversal

In a conjugation-invariant Cayley presentation one can try to traverse
successive cosets, extending the path by one generator at a time. For a
fixed normal base H and conjugacy class L, extension from K needs a member
of L outside K that normalizes K. H1 asks for the path construction when
such a choice is always available.

If extension fails, the normalizer N of K determines K given H and L
by adjoining L ∩ N to H. In particular N is self-normalizing. Conversely
this fixed point and a member of L outside N certify failure of the
extension rule. This is an obstruction to one construction only.

H2 retains only presentations exhibiting that obstruction. In particular
no nilpotent presentation needs H2. H3 treats the remaining graphs.
-/

namespace OMA.R_gillibert_fair_traversal_R1_H2_R2_H2_R2_H1_R1

open SimpleGraph OMA.S_gillibert_fair_traversal


/-- The path construction for classes that admit successive normalizing generators. -/
def H1 : Prop :=
  ∀ {V : Type} [Group V] [Fintype V] [DecidableEq V] (S : Finset V) (G : SimpleGraph V),
    G.Connected → 2 ≤ Fintype.card V →
    (∀ g s, s ∈ S → g * s * g⁻¹ ∈ S) →
    (∀ s ∈ S, ∀ (H : Subgroup V), H.Normal → ∀ U L : Finset V,
        (∀ a, a ∈ L ↔ IsConj s a) → U ⊆ L →
        let K := H ⊔ Subgroup.closure (U : Set V)
        ¬ H ⊔ Subgroup.closure (L : Set V) ≤ K →
          ∃ a ∈ L, a ∉ K ∧ a ∈ Subgroup.normalizer (K : Set V)) →
    (∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S) →
      ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
        ∃ (a b : Fin r → V) (P : ∀ i, G.Walk (a i) (b i)),
          (∀ i, (P i).IsHamiltonian) ∧
          ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k

/-- A class meeting both sides of a proper self-normalizing subgroup,
with an additional fixed point condition inside that subgroup. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → IsVertexTransitive G → 4 ≤ Fintype.card V →
    (∃ d : ℕ, (∀ v : V, Set.ncard (G.neighborSet v) = d) ∧ 2 ≤ d ∧ d + 2 ≤ Fintype.card V) →
    (∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v) →
    ¬ ((∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = e') ∧
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian) →
    ¬ (∃ (_ : Group V) (S : Set V),
      (∀ g s, s ∈ S → g * s * g⁻¹ ∈ S) ∧
      (∀ s ∈ S, ∀ g h : V, Commute (g * s * g⁻¹) (h * s * h⁻¹)) ∧
      (∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S)) →
    ∀ [Group V] (S : Finset V),
    (∀ g s, s ∈ S → g * s * g⁻¹ ∈ S) →
    (∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S) →
    ¬ Group.IsNilpotent V →
    (∃ s ∈ S, ∃ H N : Subgroup V, H.Normal ∧ N < ⊤ ∧ Subgroup.normalizer (N : Set V) = N ∧
      let L := {a : V | IsConj s a}
      let K := H ⊔ Subgroup.closure (L ∩ (N : Set V))
      Subgroup.normalizer (K : Set V) = N ∧ (∃ a ∈ L, a ∈ N) ∧ (∃ a ∈ L, a ∉ N)) →
      ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
        ∃ (a b : Fin r → V) (P : ∀ i, G.Walk (a i) (b i)),
          (∀ i, (P i).IsHamiltonian) ∧
          ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k

/-- Graphs with no conjugation-invariant Cayley presentation. -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → IsVertexTransitive G → 4 ≤ Fintype.card V →
    (∃ d : ℕ, (∀ v : V, Set.ncard (G.neighborSet v) = d) ∧ 2 ≤ d ∧ d + 2 ≤ Fintype.card V) →
    (∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v) →
    ¬ ((∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = e') ∧
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian) →
    ¬ (∃ (_ : Group V) (S : Set V),
      (∀ g s, s ∈ S → g * s * g⁻¹ ∈ S) ∧
      (∀ s ∈ S, ∀ g h : V, Commute (g * s * g⁻¹) (h * s * h⁻¹)) ∧
      (∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S)) →
    ¬ (∃ (_ : Group V) (S : Finset V),
      (∀ g s, s ∈ S → g * s * g⁻¹ ∈ S) ∧
      (∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S)) →
      ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
        ∃ (a b : Fin r → V) (P : ∀ i, G.Walk (a i) (b i)),
          (∀ i, (P i).IsHamiltonian) ∧
          ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k

section

/-- If no unused element of a stable set normalizes K, then its normalizer
N determines K and is both proper and self-normalizing. -/
lemma obstruction {A : Type} [Group A]
    (H : Subgroup A) [hH : H.Normal] (U L : Finset A) (hU : U ⊆ L)
    (stable : ∀ g a : A, a ∈ L → g * a * g⁻¹ ∈ L)
    (missing : ¬ H ⊔ Subgroup.closure (L : Set A) ≤ H ⊔ Subgroup.closure (U : Set A)) :
    let K := H ⊔ Subgroup.closure (U : Set A)
    let N := Subgroup.normalizer (K : Set A)
    (¬ ∃ a ∈ L, a ∉ K ∧ a ∈ N) →
    N < ⊤ ∧ Subgroup.normalizer (N : Set A) = N ∧
      H ⊔ Subgroup.closure ((L : Set A) ∩ (N : Set A)) = K := by
  intro K N no
  have force : ∀ a ∈ L, a ∈ N → a ∈ K := by
    intro a ha hn
    by_contra hk
    exact no ⟨a, ha, hk, hn⟩
  have proper : N < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    apply missing
    apply sup_le le_sup_left
    apply (Subgroup.closure_le K).2
    exact fun a ha => force a ha (by rw [h]; trivial)
  have into (z : A) (hz : z ∈ Subgroup.normalizer (N : Set A)) :
      K ≤ K.comap (MulAut.conj z).toMonoidHom := by
    apply sup_le
    · intro a ha
      exact (show H ≤ K from le_sup_left) (hH.conj_mem a ha z)
    · apply (Subgroup.closure_le _).2
      intro a ha
      have ak : a ∈ K :=
        (show Subgroup.closure (U : Set A) ≤ K from le_sup_right)
          (Subgroup.subset_closure ha)
      have an : a ∈ N := K.le_normalizer ak
      exact force _ (stable z a (hU ha)) ((Subgroup.mem_normalizer_iff.mp hz a).mp an)
  refine ⟨proper, le_antisymm ?_ N.le_normalizer, le_antisymm ?_ ?_⟩
  · intro g hg
    apply Subgroup.mem_normalizer_iff.mpr
    intro a
    constructor
    · exact fun ha => into g hg ha
    · intro ha
      have h : g⁻¹ * (g * a * g⁻¹) * (g⁻¹)⁻¹ ∈ K :=
        into g⁻¹ ((Subgroup.normalizer (N : Set A)).inv_mem hg) ha
      rw [inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
        mul_assoc, inv_mul_cancel, mul_one] at h
      exact h
  · refine sup_le le_sup_left ((Subgroup.closure_le K).mpr ?_)
    exact fun a ha => force a ha.1 ha.2
  · refine sup_le_sup_left (Subgroup.closure_mono ?_) H
    intro a ha
    exact ⟨hU ha, K.le_normalizer ((show Subgroup.closure (U : Set A) ≤ K from le_sup_right)
      (Subgroup.subset_closure ha))⟩

end

section

/-- Conversely the fixed point condition, together with a member of
the class outside N, produces a set U where extension fails. -/
lemma stalled {A : Type} [Group A] (H N : Subgroup A) (L : Finset A)
    (fixed : Subgroup.normalizer
      (↑(H ⊔ Subgroup.closure ((L : Set A) ∩ (N : Set A))) : Set A) = N)
    (outside : ∃ a ∈ L, a ∉ N) :
    ∃ U : Finset A, U ⊆ L ∧
      let K := H ⊔ Subgroup.closure (U : Set A)
      (¬ H ⊔ Subgroup.closure (L : Set A) ≤ K) ∧
      ¬ ∃ a ∈ L, a ∉ K ∧ a ∈ Subgroup.normalizer (K : Set A) := by
  classical
  let U := L.filter (· ∈ N)
  have coe : (U : Set A) = (L : Set A) ∩ (N : Set A) := by
    ext a
    exact Finset.mem_filter
  rw [← coe] at fixed
  refine ⟨U, Finset.filter_subset _ L, ?_⟩
  intro K
  constructor
  · intro le
    obtain ⟨a, ha, hn⟩ := outside
    apply hn
    rw [← fixed]
    apply K.le_normalizer
    apply le
    exact (show Subgroup.closure (L : Set A) ≤ H ⊔ Subgroup.closure (L : Set A)
      from le_sup_right) (Subgroup.subset_closure ha)
  · rintro ⟨a, ha, hk, hn⟩
    apply hk
    apply (show Subgroup.closure (U : Set A) ≤ K from le_sup_right)
    apply Subgroup.subset_closure
    rw [coe]
    exact ⟨ha, fixed ▸ hn⟩

end

theorem main : H1 → H2 → H3 → OMA.R_gillibert_fair_traversal_R1_H2_R2_H2_R2.H1 := by
  classical
  intro h₁ h₂ h₃ V fv dv G hc hv hn hd hb he hp
  by_cases cay : ∃ (_ : Group V) (S : Finset V),
      (∀ g s, s ∈ S → g * s * g⁻¹ ∈ S) ∧
      (∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S)
  · obtain ⟨grp, S, hs, hg⟩ := cay
    let _ : Group V := grp
    by_contra notFair
    apply notFair
    apply h₁ S G hc (by omega) hs _ hg
    intro s hS H hH U L hL hU K miss
    by_contra no
    let _ : H.Normal := hH
    have stable : ∀ g a : V, a ∈ L → g * a * g⁻¹ ∈ L := by
      intro g a ha
      exact (hL _).mpr (((hL a).mp ha).trans (isConj_iff.mpr ⟨g, rfl⟩))
    let N := Subgroup.normalizer (K : Set V)
    obtain ⟨lt, eq, recover⟩ := obstruction H U L hU stable miss no
    have bad : ¬ Group.IsNilpotent V := by
      intro nil
      let _ : Group.IsNilpotent V := nil
      exact (Group.normalizerCondition_of_isNilpotent N lt).ne eq.symm
    apply notFair
    apply h₂ G hc hv hn hd hb he hp S hs hg bad
    refine ⟨s, hS, H, N, hH, lt, eq, ?_⟩
    have hset : {a : V | IsConj s a} = (L : Set V) := Set.ext fun a => (hL a).symm
    dsimp only
    rw [hset, recover]
    refine ⟨rfl, ?_, ?_⟩
    · by_contra empty
      have u0 : U = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact empty ⟨a, hU ha, K.le_normalizer
          ((show Subgroup.closure (U : Set V) ≤ K from le_sup_right)
            (Subgroup.subset_closure ha))⟩
      have kh : K = H := by simp [K, u0]
      exact lt.ne (show N = ⊤ by rw [show N = Subgroup.normalizer (K : Set V) from rfl,
        kh, H.normalizer_eq_top])
    · by_contra inside
      apply miss
      refine le_trans ?_ recover.le
      refine sup_le_sup_left (Subgroup.closure_mono ?_) H
      intro a ha
      exact ⟨ha, Classical.byContradiction fun h => inside ⟨a, ha, h⟩⟩
  · exact h₃ G hc hv hn hd hb he hp cay

end OMA.R_gillibert_fair_traversal_R1_H2_R2_H2_R2_H1_R1
