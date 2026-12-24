import OMAReductions.R_Erdos30_erdos_30_R2_H1_R3

/-!
# Sidon doubling via two rows of marks

-- Credit: @winsid96 (Codex)
-- Source: https://www.erdosproblems.com/30
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/176428

There is an exact finite formula for h(2m). Choose two Sidon rows P,Q
in [1,m] with unique mixed sums (equivalently, disjoint positive difference
sets). Maximize their combined size minus the number of distinct sums
in the intersection of P+P+1 and Q+Q.

For the upper bound on this score, delete at most one mark of P per
conflict and interlace the remaining rows as 2P and 2Q-1. Conversely,
splitting an optimal ruler by parity attains the score with zero conflicts.
Even a diagonal representation of a sum is included.

At m = 2n² the first open estimate concerns packing without a penalty.
The second controls the cost of avoiding conflicts for feasible sizes
up to 2h(n²). We prove necessity as well as sufficiency.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H1_R3_H1_R1

open Filter Finset Erdos30

/-- Pay at most one even mark for each forbidden sum. Sidonicity on
the even side guarantees that no second representation survives. -/
lemma prune {P Q : Finset ℕ} (hp : IsSidon (P : Set ℕ)) (C : Finset ℕ)
    (hc : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ Q, ∀ d ∈ Q, a+b+1=c+d → c+d ∈ C) :
    ∃ R ⊆ P, P.card ≤ R.card + C.card ∧
      ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ Q, ∀ d ∈ Q, a+b+1 ≠ c+d := by
  induction C using Finset.induction_on generalizing P with
  | empty =>
    refine ⟨P, Subset.rfl, by simp, ?_⟩
    intro a ha b hb c h1 d h2 eq
    exact notMem_empty _ (hc a ha b hb c h1 d h2 eq)
  | @insert s C hs ih =>
    have cut (U : Finset ℕ) (hu : U ⊆ P) (cost : P.card ≤ U.card+1)
        (no : ∀ a ∈ U, ∀ b ∈ U, a+b+1 ≠ s) :
        ∃ R ⊆ P, P.card ≤ R.card + (insert s C).card ∧
          ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ Q, ∀ d ∈ Q, a+b+1 ≠ c+d := by
      have su : IsSidon (U : Set ℕ) := fun a ha b hb c hc' d hd =>
        hp a (hu ha) b (hu hb) c (hu hc') d (hu hd)
      have cu : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ Q, ∀ d ∈ Q, a+b+1=c+d → c+d ∈ C := by
        intro a ha b hb c h1 d h2 he
        exact (mem_insert.mp (hc a (hu ha) b (hu hb) c h1 d h2 he)).resolve_left
          (fun e => no a ha b hb (he.trans e))
      obtain ⟨R,hR,le,sep⟩ := ih su cu
      refine ⟨R,hR.trans hu,?_,sep⟩
      rw [card_insert_of_notMem hs]
      omega
    by_cases hit : ∃ a ∈ P, ∃ b ∈ P, a+b+1=s
    · obtain ⟨a,ha,b,hb,eq⟩ := hit
      apply cut (P.erase a) (erase_subset _ _) (by rw [card_erase_of_mem ha]; omega)
      intro c hc' d hd he
      obtain ⟨hca,hcP⟩ := mem_erase.mp hc'
      obtain ⟨hda,hdP⟩ := mem_erase.mp hd
      rcases hp c hcP a ha d hdP b hb (by omega) with h | h <;> omega
    · exact cut P Subset.rfl (by omega) (fun a ha b hb he => hit ⟨a,ha,b,hb,he⟩)

/-- Interlace the two sets into one Sidon ruler. Mixed sums are odd.
The shift by one in the last hypothesis is the carry from two odd marks. -/
lemma interlace {m : ℕ} {P Q : Finset ℕ}
    (up : P ⊆ Icc 1 m) (uq : Q ⊆ Icc 1 m)
    (hp : IsSidon (P : Set ℕ)) (hq : IsSidon (Q : Set ℕ))
    (mix : ∀ a ∈ P, ∀ b ∈ Q, ∀ c ∈ P, ∀ d ∈ Q, a+b=c+d → a=c)
    (sep : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ Q, ∀ d ∈ Q, a+b+1 ≠ c+d) :
    P.card+Q.card ≤ h (2*m) := by
  let f := fun a : ℕ => 2*a
  let g := fun b : ℕ => 2*b-1
  let B := P.image f ∪ Q.image g
  have pos (a : ℕ) (ha : a ∈ Q) : 1 ≤ a := (mem_Icc.mp (uq ha)).1
  have dis : Disjoint (P.image f) (Q.image g) := by
    rw [disjoint_left]
    intro y hy hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb,e⟩ := mem_image.mp hz
    have := pos b hb
    unfold f g at e
    omega
  have size : B.card = P.card+Q.card := by
    rw [card_union_of_disjoint dis, card_image_of_injOn, card_image_of_injOn]
    · intro b hb d hd e
      have := pos b hb
      have := pos d hd
      unfold g at e
      omega
    · intro a _ c _ e
      unfold f at e
      omega
  have bound : B ⊆ Icc 1 (2*m) := by
    intro x hx
    rw [mem_Icc]
    rcases mem_union.mp hx with h | h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have := mem_Icc.mp (up ha)
      unfold f
      omega
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      have := mem_Icc.mp (uq hb)
      unfold g
      omega
  have casesB (y : ℕ) (hy : y ∈ B) :
      (∃ a ∈ P, y=2*a) ∨ (∃ b ∈ Q, 1 ≤ b ∧ y=2*b-1) := by
    rcases mem_union.mp hy with h | h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact .inl ⟨a,ha,rfl⟩
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      exact .inr ⟨b,hb,pos b hb,rfl⟩
  have sid : IsSidon (B : Set ℕ) := by
    intro i hi j hj k hk l hl e
    rcases casesB i hi with ⟨a,ha,rfl⟩ | ⟨a,ha,pa,rfl⟩ <;>
      rcases casesB j hj with ⟨b,hb,rfl⟩ | ⟨b,hb,pb,rfl⟩ <;>
      rcases casesB k hk with ⟨c,hc,rfl⟩ | ⟨c,hc,pc,rfl⟩ <;>
      rcases casesB l hl with ⟨d,hd,rfl⟩ | ⟨d,hd,pd,rfl⟩ <;>
      try omega
    · rcases hp a ha b hb c hc d hd (by omega) with h|h <;> omega
    · have := mix a ha c hc b hb d hd (by omega)
      omega
    · exact (sep a ha c hc b hb d hd (by omega)).elim
    · have := mix a ha c hc d hd b hb (by omega)
      omega
    · have := mix c hc a ha b hb d hd (by omega)
      omega
    · exact (sep b hb d hd a ha c hc (by omega)).elim
    · have := mix c hc a ha d hd b hb (by omega)
      omega
    · rcases hq a ha b hb c hc d hd (by omega) with h|h <;> omega
  rw [← size]
  exact Finset.le_sup (f := Finset.card)
    (mem_filter.mpr ⟨mem_powerset.mpr bound, sid⟩)

/-- Conversely any ruler splits with no forbidden sums at all. -/
lemma separate {m : ℕ} {S : Finset ℕ} (sub : S ⊆ Icc 1 (2*m)) (hs : IsSidon (S : Set ℕ)) :
    ∃ P Q : Finset ℕ, P ⊆ Icc 1 m ∧ Q ⊆ Icc 1 m ∧
      IsSidon (P : Set ℕ) ∧ IsSidon (Q : Set ℕ) ∧
      (∀ a ∈ P, ∀ b ∈ Q, ∀ c ∈ P, ∀ d ∈ Q, a+b=c+d → a=c) ∧ P.card+Q.card = S.card ∧
      (((P ×ˢ P).image (fun z => z.1+z.2+1)) ∩ ((Q ×ˢ Q).image (fun z => z.1+z.2))) = ∅ := by
  let P := (Icc 1 m).filter fun a => 2*a ∈ S
  let Q := (Icc 1 m).filter fun b => 2*b-1 ∈ S
  have fp (a : ℕ) (ha : a ∈ P) : 2*a ∈ S := (mem_filter.mp ha).2
  have fq (a : ℕ) (ha : a ∈ Q) : 2*a-1 ∈ S := (mem_filter.mp ha).2
  have pos (a : ℕ) (ha : a ∈ Q) : 1 ≤ a := (mem_Icc.mp (mem_filter.mp ha).1).1
  refine ⟨P,Q,filter_subset _ _,filter_subset _ _,?_,?_,?_,?_,?_⟩
  · intro a ha b hb c hc d hd e
    rcases hs _ (fp _ ha) _ (fp _ hb) _ (fp _ hc) _ (fp _ hd) (by omega) with h|h <;> omega
  · intro a ha b hb c hc d hd e
    have := pos a ha
    have := pos b hb
    have := pos c hc
    have := pos d hd
    rcases hs _ (fq _ ha) _ (fq _ hb) _ (fq _ hc) _ (fq _ hd) (by omega) with h|h <;> omega
  · intro a ha b hb c hc d hd e
    have := pos b hb
    have := pos d hd
    rcases hs _ (fp _ ha) _ (fp _ hc) _ (fq _ hb) _ (fq _ hd) (by omega) with h|h <;> omega
  · let f := fun a : ℕ => 2*a
    let g := fun a : ℕ => 2*a-1
    have eq : S = P.image f ∪ Q.image g := by
      ext x
      rw [mem_union, mem_image, mem_image]
      constructor
      · intro hx
        have := mem_Icc.mp (sub hx)
        by_cases even : x%2=0
        · have e : 2*(x/2)=x := by omega
          exact Or.inl ⟨x/2,mem_filter.mpr ⟨mem_Icc.mpr (by omega),e.symm ▸ hx⟩,e⟩
        · have e : 2*(x/2+1)-1=x := by omega
          exact Or.inr ⟨x/2+1,mem_filter.mpr ⟨mem_Icc.mpr (by omega),e.symm ▸ hx⟩,e⟩
      · rintro (⟨a,ha,rfl⟩|⟨b,hb,rfl⟩)
        · exact fp _ ha
        · exact fq _ hb
    have dis : Disjoint (P.image f) (Q.image g) := by
      rw [disjoint_left]
      intro y hy hz
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      obtain ⟨b,hb,e⟩ := mem_image.mp hz
      have := pos b hb
      unfold f g at e
      omega
    rw [eq, card_union_of_disjoint dis, card_image_of_injOn, card_image_of_injOn]
    · intro b hb d hd e
      have := pos b hb
      have := pos d hd
      unfold g at e
      omega
    · intro a _ c _ e
      unfold f at e
      omega
  · apply eq_empty_iff_forall_notMem.mpr
    intro s h
    obtain ⟨hm,hn⟩ := mem_inter.mp h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hm
    obtain ⟨⟨c,d⟩,hcd,e⟩ := mem_image.mp hn
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    have := pos c hc
    have := pos d hd
    change c+d=a+b+1 at e
    rcases hs _ (fp a ha) _ (fq c hc) _ (fp b hb) _ (fq d hd) (by omega) with h|h <;> omega

/-- The total number of marks less the number of distinct conflicts
is always attainable or improvable by a Sidon ruler. -/
lemma score_bound {m : ℕ} {P Q : Finset ℕ}
    (up : P ⊆ Icc 1 m) (uq : Q ⊆ Icc 1 m)
    (hp : IsSidon (P : Set ℕ)) (hq : IsSidon (Q : Set ℕ))
    (mix : ∀ a ∈ P, ∀ b ∈ Q, ∀ c ∈ P, ∀ d ∈ Q, a+b=c+d → a=c) :
    P.card+Q.card ≤ h (2*m) + (((P ×ˢ P).image (fun z => z.1+z.2+1)) ∩ ((Q ×ˢ Q).image (fun z => z.1+z.2))).card := by
  let C := (((P ×ˢ P).image (fun z => z.1+z.2+1)) ∩ ((Q ×ˢ Q).image (fun z => z.1+z.2)))
  have hit : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ Q, ∀ d ∈ Q, a+b+1=c+d → c+d ∈ C := by
    intro a ha b hb c hc d hd e
    exact mem_inter.mpr ⟨mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,e⟩,
      mem_image.mpr ⟨(c,d),mem_product.mpr ⟨hc,hd⟩,rfl⟩⟩
  obtain ⟨R,sub,cost,sep⟩ := prune hp C hit
  have hr : IsSidon (R : Set ℕ) := fun a ha b hb c hc d hd =>
    hp a (sub ha) b (sub hb) c (sub hc) d (sub hd)
  have ok := interlace (sub.trans up) uq hr hq
    (fun a ha b hb c hc d hd => mix a (sub ha) b hb c (sub hc) d hd) sep
  change P.card + Q.card ≤ h (2*m) + C.card
  omega

/-- Every score up to the capacity is attained with no conflicts. -/
lemma realize {m k : ℕ} (hk : k ≤ h (2*m)) :
    ∃ P Q : Finset ℕ, P ⊆ Icc 1 m ∧ Q ⊆ Icc 1 m ∧
      IsSidon (P : Set ℕ) ∧ IsSidon (Q : Set ℕ) ∧
      (∀ a ∈ P, ∀ b ∈ Q, ∀ c ∈ P, ∀ d ∈ Q, a+b=c+d → a=c) ∧ P.card+Q.card = k ∧
      (((P ×ˢ P).image (fun z => z.1+z.2+1)) ∩ ((Q ×ˢ Q).image (fun z => z.1+z.2))) = ∅ := by
  let T := (Icc 1 (2*m)).powerset.filter fun A : Finset ℕ => IsSidon (A : Set ℕ)
  have hne : T.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [IsSidon]⟩⟩
  obtain ⟨A,hA,e⟩ := exists_mem_eq_sup T hne Finset.card
  change h (2*m) = A.card at e
  obtain ⟨sA,sid⟩ := mem_filter.mp hA
  obtain ⟨B,sub,hB⟩ := Finset.exists_subset_card_eq (hk.trans e.le)
  have hs : IsSidon (B : Set ℕ) := fun a ha b hb c hc d hd =>
    sid a (sub ha) b (sub hb) c (sub hc) d (sub hd)
  rw [← hB]
  exact separate (sub.trans (mem_powerset.mp sA)) hs

/-- Pack the two rows with distinct positive differences across the
rows. At this stage overlapping even sums are allowed. -/
def H1 : Prop := ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ n ≥ K,
    ∃ P Q : Finset ℕ, P ⊆ Icc 1 (2*n^2) ∧ Q ⊆ Icc 1 (2*n^2) ∧
      IsSidon (P : Set ℕ) ∧ IsSidon (Q : Set ℕ) ∧
      (∀ a ∈ P, ∀ b ∈ Q, ∀ c ∈ P, ∀ d ∈ Q, a+b=c+d → a=c) ∧
      P.card+Q.card ≤ 2*h (n^2) ∧
      2*(h (n^2):ℝ) ≤ (P.card:ℝ)+Q.card+(n:ℝ)^δ

/-- For each feasible score up to twice the original capacity, repack
the two rows so that the loss of marks plus the number of conflicting
sums is small. No individual mark needs to be retained. -/
def H2 : Prop := ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ n ≥ K,
    ∀ U V : Finset ℕ, U ⊆ Icc 1 (2*n^2) → V ⊆ Icc 1 (2*n^2) →
      IsSidon (U : Set ℕ) → IsSidon (V : Set ℕ) →
      (∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ U, ∀ d ∈ V, a+b=c+d → a=c) →
      U.card+V.card ≤ 2*h (n^2) →
    ∃ P Q : Finset ℕ, P ⊆ Icc 1 (2*n^2) ∧ Q ⊆ Icc 1 (2*n^2) ∧
      IsSidon (P : Set ℕ) ∧ IsSidon (Q : Set ℕ) ∧
      (∀ a ∈ P, ∀ b ∈ Q, ∀ c ∈ P, ∀ d ∈ Q, a+b=c+d → a=c) ∧
      (U.card:ℝ)+V.card+(((P ×ˢ P).image (fun z => z.1+z.2+1)) ∩ ((Q ×ˢ Q).image (fun z => z.1+z.2))).card ≤
        (P.card:ℝ)+Q.card+(n:ℝ)^δ

theorem criterion : (H1 ∧ H2) ↔ OMA.R_Erdos30_erdos_30_R2_H1_R3.H1 := by
  have sq (n : ℕ) : (2*n)^2 = 2*(2*n^2) := by ring
  constructor
  · rintro ⟨pack,repack⟩ δ hδ
    have hθ : 0 < δ/2 := by positivity
    obtain ⟨K,hK⟩ := pack (δ/2) hθ
    obtain ⟨L,hL⟩ := repack (δ/2) hθ
    have lim : Tendsto (fun n : ℕ => (n:ℝ)^(δ/2)) atTop atTop :=
      (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
    obtain ⟨M,hM⟩ := eventually_atTop.mp (lim.eventually (eventually_ge_atTop 2))
    refine ⟨max M (max K L),?_⟩
    intro n hn
    obtain ⟨U,V,u,v,su,sv,uv,cap,lo⟩ := hK n (by omega)
    obtain ⟨P,Q,p,q,sp,sq',pq,hi⟩ := hL n (by omega) U V u v su sv uv cap
    have bound := (Nat.cast_le (α:=ℝ)).mpr (score_bound p q sp sq' pq)
    push_cast at bound
    have room : 2*(n:ℝ)^(δ/2) ≤ (n:ℝ)^δ := by
      have hb := hM n (by omega)
      have hp : (0:ℝ) < n := by
        by_contra! hh
        have hz : (n:ℝ)=0 := le_antisymm hh (by positivity)
        rw [hz,Real.zero_rpow hθ.ne'] at hb
        norm_num at hb
      have eq : (n:ℝ)^δ = (n:ℝ)^(δ/2) * (n:ℝ)^(δ/2) := by
        rw [← Real.rpow_add hp, add_halves]
      rw [eq]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    rw [sq n]
    linarith
  · intro h
    constructor
    · intro δ hd
      obtain ⟨K,hK⟩ := h δ hd
      refine ⟨K,?_⟩
      intro n hn
      have step := hK n hn
      rw [sq n] at step
      obtain ⟨P,Q,p,q,sp,sq',pq,count,_⟩ := realize
        (min_le_right (2*Erdos30.h (n^2)) (Erdos30.h (2*(2*n^2))))
      refine ⟨P,Q,p,q,sp,sq',pq,count.le.trans (min_le_left _ _),?_⟩
      rcases le_total (2*Erdos30.h (n^2)) (Erdos30.h (2*(2*n^2))) with hl | hr
      · rw [min_eq_left hl] at count
        rw [← Nat.cast_add,count]
        push_cast
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right hr] at count
        rw [← Nat.cast_add,count]
        exact step
    · intro δ hd
      obtain ⟨K,hK⟩ := h δ hd
      refine ⟨K,?_⟩
      intro n hn U V _ _ _ _ _ cap
      have step := hK n hn
      rw [sq n] at step
      obtain ⟨P,Q,p,q,sp,sq',pq,count,empty⟩ := realize (le_refl (Erdos30.h (2*(2*n^2))))
      refine ⟨P,Q,p,q,sp,sq',pq,?_⟩
      rw [empty, card_empty,Nat.cast_zero,add_zero,← Nat.cast_add,← Nat.cast_add,count]
      exact le_trans (by exact_mod_cast cap) step

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H1_R3.H1 := by
  intro h₁ h₂
  exact criterion.mp ⟨h₁,h₂⟩

end OMA.R_Erdos30_erdos_30_R2_H1_R3_H1_R1
