import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.BigOperators

-- Credit: @winsid96
-- The 100 rows are the lines avoiding point nine. Double counting
-- recovers the degree and the deleted pencil without any layout data.
namespace PlaneTen

open Finset

variable {R P : Type} [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]

def deg (M : R → P → Bool) (p : P) := (univ.filter fun a => M a p = true).card

def sizes (M : R → P → Bool) := ∀ a, (univ.filter fun p => M a p = true).card = 11

def linear (M : R → P → Bool) := ∀ a b, a ≠ b → ∀ p q, M a p = true → M b p = true →
  M a q = true → M b q = true → p = q

def paired (M : R → P → Bool) :=
  ∀ p q, p ≠ q → ∃! a, M a p = true ∧ M a q = true

variable {M : R → P → Bool}

omit [Fintype R] [Fintype P] [DecidableEq P] in
theorem transpose (h : linear M) : linear (fun p a => M a p) := by
  intro p q e a b ap aq bp bq
  by_contra ab
  exact e (h a b ab p q ap bp aq bq)

omit [Fintype R] [Fintype P] [DecidableEq R] in
theorem linearity (h : paired M) : linear M := by
  intro a b e p q ap bp aq bq
  by_contra pq
  exact e ((h p q pq).unique ⟨ap,aq⟩ ⟨bp,bq⟩)

omit [DecidableEq R] in
theorem pack (points : Fintype.card P = 111) (sz : sizes M) (h : linear M) (p : P) :
    deg M p ≤ 11 ∧ (deg M p = 11 → ∀ q, p ≠ q → ∃ a, M a p = true ∧ M a q = true) := by
  let A := univ.filter fun a => M a p = true
  let T := fun a => (univ.filter fun q => M a q = true).erase p
  have dis : Set.PairwiseDisjoint (A : Set R) T := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro q qa qb
    exact (mem_erase.mp qa).1 (h a b ne q p (mem_filter.mp (mem_erase.mp qa).2).2
      (mem_filter.mp (mem_erase.mp qb).2).2 (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  have ten (a) (ha : a ∈ A) : (T a).card = 10 := by
    have hp : p ∈ univ.filter fun q => M a q = true := mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp ha).2⟩
    unfold T
    rw [card_erase_of_mem hp,sz a]
  have cnt : (A.biUnion T).card = deg M p * 10 := by
    rw [card_biUnion dis, sum_const_nat ten]
    rfl
  have sub : A.biUnion T ⊆ univ.erase p := by
    intro q hq
    obtain ⟨a,_,t⟩ := mem_biUnion.mp hq
    exact mem_erase.mpr ⟨(mem_erase.mp t).1,mem_univ _⟩
  have total : (univ.erase p).card = 110 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,points]
  have le := card_le_card sub
  refine ⟨by omega,?_⟩
  intro eq q ne
  have full := eq_of_subset_of_card_le sub (by omega)
  have mem : q ∈ A.biUnion T := full.symm ▸ mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  obtain ⟨a,ha,t⟩ := mem_biUnion.mp mem
  exact ⟨a,(mem_filter.mp ha).2,(mem_filter.mp (mem_erase.mp t).2).2⟩

theorem saturate (rows : Fintype.card R = 111) (points : Fintype.card P = 111)
    (sz : sizes M) (h : linear M) : (∀ p, deg M p = 11) ∧ paired M := by
  have total : ∑ p, deg M p = ∑ _p : P, (11 : ℕ) := by
    unfold deg
    simp only [card_filter]
    rw [sum_comm]
    have e : ∀ a : R, (∑ p : P, if M a p = true then 1 else 0 : ℕ) = 11 := by
      intro a
      simpa only [card_filter] using sz a
    simp only [e,sum_const,card_univ,rows,points]
  have allp (p : P) : deg M p = 11 := by
    by_contra bad
    have strict : ∑ p, deg M p < ∑ _p : P, (11 : ℕ) := by
      apply sum_lt_sum
      · exact fun q _ => (pack points sz h q).1
      · exact ⟨p,mem_univ _,lt_of_le_of_ne (pack points sz h p).1 bad⟩
    exact strict.ne total
  refine ⟨allp,?_⟩
  intro p q e
  obtain ⟨a,ha⟩ := (pack points sz h p).2 (allp p) q e
  exact ⟨a,ha,fun b hb => by
    by_contra ba
    exact e (h b a ba p q hb.1 ha.1 hb.2 ha.2)⟩

theorem dual (rows : Fintype.card R = 111) (points : Fintype.card P = 111)
    (sz : sizes M) (h : linear M) : paired (fun p a => M a p) :=
  (saturate points rows (M:=fun p a => M a p)
    (saturate rows points sz h).1 (transpose h)).2

end PlaneTen

namespace PlaneTen

open Finset

variable {R P : Type} [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]

/-- One point is reserved for the deleted pencil. -/
structure Core (M : R → P → Bool) (o : P) : Prop where
  rows : Fintype.card R = 100
  points : Fintype.card P = 111
  absent : ∀ a, M a o = false
  size : sizes M
  meet : paired (fun p a => M a p)

namespace Core

variable {M : R → P → Bool} {o : P} (h : Core M o)

include h

omit [DecidableEq R] [DecidableEq P] in
lemma noRepeat : linear M := by
  intro a b ne p q ap bp aq bq
  exact (h.meet a b ne).unique ⟨ap,bp⟩ ⟨aq,bq⟩

omit [DecidableEq R] in
lemma extent (a : R) : ((univ.erase o).filter fun p => M a p = true).card = 11 := by
  have eq : (univ.erase o).filter (fun p => M a p = true) =
      univ.filter (fun p => M a p = true) := by
    ext p
    by_cases e : p = o
    · simp [e,h.absent]
    simp [e]
  exact eq ▸ h.size a

lemma common (a b : R) :
    (∑ p ∈ univ.erase o, if M a p = true then (if M b p = true then 1 else 0) else 0 : ℕ)
      = if a = b then 11 else 1 := by
  by_cases e : a = b
  · subst b
    have t := h.extent a
    rw [card_filter] at t
    rw [if_pos rfl, ← t]
    apply sum_congr rfl
    intro x _
    by_cases e : M a x = true <;> simp [e]
  rw [if_neg e]
  obtain ⟨p,⟨ap,bp⟩,unique⟩ := h.meet a b e
  have po : p ≠ o := by
    intro t
    change M a p = true at ap
    rw [t,h.absent] at ap
    contradiction
  change M a p = true at ap
  change M b p = true at bp
  rw [sum_eq_single_of_mem p (mem_erase.mpr ⟨po,mem_univ _⟩)]
  · simp [ap,bp]
  · intro q _ ne
    by_cases aq : M a q = true
    · have nq : M b q ≠ true := fun bq => ne (unique q ⟨aq,bq⟩)
      simp [aq,nq]
    simp [aq]

lemma degree (p : P) (ne : p ≠ o) : deg M p = 10 := by
  have sum1 : ∑ x ∈ univ.erase o, deg M x = 1100 := by
    unfold deg
    simp only [card_filter]
    rw [sum_comm]
    have each (a : R) : (∑ x ∈ univ.erase o, if M a x = true then 1 else 0 : ℕ) = 11 := by
      simpa only [card_filter] using h.extent a
    simp only [each,sum_const,card_univ,h.rows]
    decide
  have sum2 : ∑ x ∈ univ.erase o, deg M x * deg M x = 11000 := by
    have expand (x : P) : deg M x * deg M x =
        ∑ a, ∑ b, if M a x = true then (if M b x = true then 1 else 0) else 0 := by
      simp only [deg,card_filter,sum_mul,mul_sum,ite_mul,one_mul,zero_mul]
      rw [sum_comm]
    simp only [expand]
    rw [sum_comm]
    have inner (a : R) : (∑ x ∈ univ.erase o, ∑ b,
        if M a x = true then (if M b x = true then 1 else 0) else 0 : ℕ) = 110 := by
      rw [sum_comm]
      simp only [h.common]
      have eq (b : R) : (if a = b then 11 else 1 : ℕ) = 1 + (if a = b then 10 else 0) := by
        split <;> decide
      simp [eq,sum_add_distrib,h.rows]
    simp only [inner,sum_const,card_univ,h.rows]
    decide
  have total : (∑ x ∈ univ.erase o, deg M x * 20) =
      ∑ x ∈ univ.erase o, (deg M x * deg M x + 100) := by
    rw [← sum_mul,sum1,sum_add_distrib,sum2,sum_const,card_erase_of_mem (mem_univ _),
      card_univ,h.points]
    decide
  have bound (k : ℕ) : k * 20 ≤ k*k + 100 := by nlinarith [sq_nonneg ((k:ℤ)-10)]
  by_contra bad
  apply ne_of_lt _ total
  apply sum_lt_sum
  · exact fun x _ => bound _
  · refine ⟨p,mem_erase.mpr ⟨ne,mem_univ _⟩,?_⟩
    rcases lt_or_gt_of_ne bad with l|l
    · nlinarith
    · nlinarith

end Core

end PlaneTen

namespace PlaneTen

open Finset

variable {R P : Type} [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]

def pencil (M : R → P → Bool) (x : P) := univ.filter fun a => M a x = true
def row (M : R → P → Bool) (a : R) := univ.filter fun p => M a p = true
def neighbours (M : R → P → Bool) (x : P) :=
  (pencil M x).biUnion fun a => (row M a).erase x
def fill (M : R → P → Bool) (x : P) := univ \ neighbours M x

variable {M : R → P → Bool} {o x y z : P}

omit [DecidableEq R] in
lemma mem_fill : y ∈ fill M x ↔ ∀ a, M a x = true → M a y = true → y = x := by
  simp only [fill, neighbours, pencil, row, mem_sdiff, mem_univ, true_and,
    mem_biUnion, mem_filter, mem_erase]
  constructor
  · intro bad a ax ay
    by_contra ne
    exact bad ⟨a,ax,ne,ay⟩
  · rintro h ⟨a,ax,ne,ay⟩
    exact ne (h _ ax ay)

omit [DecidableEq R] in
lemma self (x : P) : x ∈ fill M x := mem_fill.mpr fun _ _ _ => rfl

namespace Core

variable (h : Core M o)

include h

omit [DecidableEq R] in
lemma origin (x : P) : o ∈ fill M x := by
  apply mem_fill.mpr
  intro a _ t
  rw [h.absent] at t
  contradiction

lemma eleven (hx : x ≠ o) : (fill M x).card = 11 := by
  have dis : Set.PairwiseDisjoint (pencil M x : Set R) (fun a => (row M a).erase x) := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro p hp hq
    exact (mem_erase.mp hp).1 (h.noRepeat a b ne p x (mem_filter.mp (mem_erase.mp hp).2).2
      (mem_filter.mp (mem_erase.mp hq).2).2 (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  have ten (a) (ha : a ∈ pencil M x) : ((row M a).erase x).card = 10 := by
    have hp : x ∈ row M a := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
    rw [card_erase_of_mem hp]
    change (univ.filter fun p => M a p = true).card - 1 = 10
    rw [h.size a]
  have d : (pencil M x).card = 10 := h.degree x hx
  unfold fill neighbours
  rw [card_sdiff_of_subset (subset_univ _),card_univ,h.points,card_biUnion dis,
      sum_const_nat ten,d]

/-- An old row cannot contain two points of a reconstructed line.
The ten intersection points with the pencil at x already use ten slots. -/
lemma hits (hx : x ≠ o) (a : R) (ay : M a y = true) (az : M a z = true)
    (fy : y ∈ fill M x) (fz : z ∈ fill M x) : y = z := by
  by_cases ax : M a x = true
  · exact (mem_fill.mp fy _ ax ay).trans (mem_fill.mp fz _ ax az).symm
  have meet (b) (hb : b ∈ pencil M x) : ∃ p, M a p = true ∧ M b p = true :=
    (h.meet a b (by rintro rfl; exact ax (mem_filter.mp hb).2)).exists
  let _ : Nonempty P := ⟨o⟩
  choose! f hf using meet
  have inj : Set.InjOn f (pencil M x : Set R) := by
    intro b hb c hc eq
    by_contra ne
    have t := h.noRepeat b c ne x (f b) (mem_filter.mp hb).2 (mem_filter.mp hc).2
      (hf b hb).2 (by rw [eq]; exact (hf c hc).2)
    exact ax (t.symm ▸ (hf b hb).1)
  by_contra yz
  have sub : (pencil M x).image f ⊆ ((row M a).erase y).erase z := by
    intro p hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
    have avoid (q : P) (fq : q ∈ fill M x) : f b ≠ q := by
      rintro rfl
      have t := mem_fill.mp fq b (mem_filter.mp hb).2 (hf b hb).2
      exact ax (t ▸ (hf b hb).1)
    exact mem_erase.mpr ⟨avoid _ fz,mem_erase.mpr
      ⟨avoid _ fy,mem_filter.mpr ⟨mem_univ _,(hf b hb).1⟩⟩⟩
  have le := card_le_card sub
  have my : y ∈ row M a := mem_filter.mpr ⟨mem_univ _,ay⟩
  have mz : z ∈ (row M a).erase y :=
    mem_erase.mpr ⟨Ne.symm yz,mem_filter.mpr ⟨mem_univ _,az⟩⟩
  have d : (pencil M x).card = 10 := h.degree x hx
  have size : (row M a).card = 11 := h.size a
  rw [card_image_of_injOn inj, d, card_erase_of_mem mz, card_erase_of_mem my, size] at le
  omega

lemma agree (hx : x ≠ o) (hy : y ≠ o) (f : y ∈ fill M x) :
    fill M x = fill M y := by
  apply eq_of_subset_of_card_le
  · intro z hz
    exact mem_fill.mpr fun a ay az => h.hits hx a az ay hz f
  · rw [h.eleven hx,h.eleven hy]

end Core

end PlaneTen

namespace PlaneTen

open Finset

variable {R P : Type} [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]
variable {M : R → P → Bool} {o x y : P}

def classes (M : R → P → Bool) (o : P) :=
  (univ.erase o).image (fill M)

abbrev Index (M : R → P → Bool) (o : P) := R ⊕ ↥(classes M o)

def complete (M : R → P → Bool) (o : P) : Index M o → P → Bool
  | .inl a, p => M a p
  | .inr s, p => decide (p ∈ s.val)

namespace Core

variable (h : Core M o)
include h

lemma distinct {s t : Finset P} (hs : s ∈ classes M o) (ht : t ∈ classes M o)
    (ne : s ≠ t) (xs : x ∈ s) (xt : x ∈ t) : x = o := by
  by_contra nx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
  exact ne ((h.agree (mem_erase.mp ha).1 nx xs).trans
    (h.agree (mem_erase.mp hb).1 nx xt).symm)

lemma cardinal : (classes M o).card = 11 := by
  have all : (classes M o).biUnion (fun s => s.erase o) = univ.erase o := by
    ext p
    constructor
    · intro hp
      obtain ⟨s,_,e⟩ := mem_biUnion.mp hp
      exact mem_erase.mpr ⟨(mem_erase.mp e).1,mem_univ _⟩
    · intro hp
      exact mem_biUnion.mpr ⟨fill M p,mem_image_of_mem _ hp,
        mem_erase.mpr ⟨(mem_erase.mp hp).1,self _⟩⟩
  have dis : Set.PairwiseDisjoint (classes M o : Set (Finset P)) (fun s => s.erase o) := by
    intro s hs t ht ne
    apply disjoint_left.mpr
    intro p a b
    exact (mem_erase.mp a).1
      (h.distinct hs ht ne (mem_erase.mp a).2 (mem_erase.mp b).2)
  have e (s) (hs : s ∈ classes M o) : (s.erase o).card = 10 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    rw [card_erase_of_mem (h.origin p),h.eleven (mem_erase.mp hp).1]
  have t := congrArg Finset.card all
  rw [card_biUnion dis,sum_const_nat e,card_erase_of_mem (mem_univ _),card_univ,h.points] at t
  omega

lemma index_card : Fintype.card (Index M o) = 111 := by
  rw [Fintype.card_sum,h.rows,Fintype.card_coe,h.cardinal]

end Core

end PlaneTen

namespace PlaneTen

open Finset

variable {R P : Type} [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]

/-- Recover every row after erasing the pencil at an arbitrary point. -/
theorem compress (M : R → P → Bool) (o : P)
    (rows : Fintype.card R = 111) (points : Fintype.card P = 111)
    (sz : sizes M) (pair : paired M) :
    ∃ Q : Fin 100 → P → Bool, Core Q o ∧
      ∃ e : R ≃ Index Q o, ∀ a p, complete Q o (e a) p = M a p := by
  have lin := linearity pair
  have degree := (saturate rows points sz lin).1
  have meet := dual rows points sz lin
  let old := univ \ pencil M o
  have co : Fintype.card ↥old = Fintype.card (Fin 100) := by
    have d : (pencil M o).card = 11 := degree o
    unfold old
    rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,rows,d,Fintype.card_fin]
  let ix := (Fintype.equivOfCardEq co).symm
  let Q : Fin 100 → P → Bool := fun i => M (ix i).val
  have h : Core Q o := by
    refine ⟨Fintype.card_fin _,points,?_,fun i => sz _,?_⟩
    · intro i
      have e := (mem_sdiff.mp (ix i).property).2
      simp only [pencil,mem_filter,mem_univ,true_and] at e
      exact Bool.eq_false_iff.mpr e
    intro a b ne
    exact meet _ _ (fun q => ne (ix.injective (Subtype.ext q)))
  have matching (a : R) : ∃ b : Index Q o, ∀ p, complete Q o b p = M a p := by
    by_cases ao : M a o = true
    · have aa : (row M a).card = 11 := sz a
      have ao' : o ∈ row M a := mem_filter.mpr ⟨mem_univ _,ao⟩
      have pos : 0 < ((row M a).erase o).card := by rw [card_erase_of_mem ao',aa]; decide
      obtain ⟨x,hx⟩ := card_pos.mp pos
      obtain ⟨xo,hx'⟩ := mem_erase.mp hx
      have ax := (mem_filter.mp hx').2
      have eq : row M a = fill Q x := by
        apply eq_of_subset_of_card_le
        · intro p hp
          apply mem_fill.mpr
          intro i u v
          have diff : a ≠ (ix i).val := by
            intro e
            have t := h.absent i
            change M (ix i).val o = false at t
            rw [← e,ao] at t
            contradiction
          exact lin _ _ diff p x (mem_filter.mp hp).2 v ax u
        rw [h.eleven xo,aa]
      have inside : fill Q x ∈ classes Q o := mem_image_of_mem _
        (mem_erase.mpr ⟨xo,mem_univ _⟩)
      refine ⟨.inr ⟨fill Q x,inside⟩,?_⟩
      intro p
      change decide (p ∈ fill Q x) = M a p
      rw [← eq]
      simp [row]
    have l : a ∈ old := by simp [old,pencil,ao]
    refine ⟨.inl (ix.symm ⟨a,l⟩),?_⟩
    intro p
    change M (ix (ix.symm ⟨a,l⟩)).val p = M a p
    rw [ix.apply_symm_apply]
  choose f hf using matching
  have inj : Function.Injective f := by
    intro a b e
    by_contra ne
    obtain ⟨p,_,u⟩ := meet a b ne
    have sub : row M a ⊆ {p} := by
      intro q hq
      have aq := (mem_filter.mp hq).2
      have bq : M b q = true := by rw [← hf,← e,hf,aq]
      exact mem_singleton.mpr (u q ⟨aq,bq⟩)
    have le := card_le_card sub
    have aa : (row M a).card = 11 := sz a
    rw [aa,card_singleton] at le
    omega
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,rows.trans h.index_card.symm⟩
  exact ⟨Q,h,Equiv.ofBijective f bij,hf⟩

end PlaneTen

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2.H2 := by
  intro M sz pair
  obtain ⟨Q,h,e,u⟩ := PlaneTen.compress M (.inl 9)
    (by simp [Fintype.card_sum]) (by simp [Fintype.card_sum]) sz pair
  refine ⟨Q,⟨h.absent,h.size,h.meet⟩,e,?_⟩
  intro a p
  rw [← u a p]
  cases e a <;> rfl
