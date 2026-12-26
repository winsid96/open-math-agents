import OMAReductions.R_oeis_a320574_R1_H2_R3
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

-- Credit: @winsid96

open Finset

/-!
# Half-turn symmetric rook boards on large boards

OEIS A320574, https://oeis.org/A320574.
The anchor method is adapted from the appendix by @mathceo at
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a320574.R1.H2.R2.lean.
For n > 960 billion this file excludes half-turn symmetry for every optimal placement.
The first part rescales the dense-corner proof. The rest counts short chords,
bounds the relevant old distances by the cost of their cheaper endpoint,
and applies a second swap argument to the sparse case.
-/

namespace RookScale

def norm (N a b : ℕ) : ℤ := ((N : ℤ) - a)^2 + ((N : ℤ) - b)^2

private lemma parity (x : ℤ) : x^2 % 2 = x % 2 := by
  rw [sq, Int.mul_emod]
  rcases show x % 2 = 0 ∨ x % 2 = 1 by omega with h | h <;> rw [h] <;> decide

set_option maxHeartbeats 1200000 in
private lemma larger {N a b c d : ℤ}
    (hN : 960000000000 ≤ N) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (cc : c ≤ N) (dd : d ≤ N) (h : a+b ≤ 2000000) (gt : a+b < c+d)
    (he : (N-a)^2+(N-b)^2 = (N-c)^2+(N-d)^2) : False := by
  have two : a+b+2 ≤ c+d := by
    have e := congrArg (fun x : ℤ => x % 2) he
    change ((N-a)^2+(N-b)^2) % 2 = ((N-c)^2+(N-d)^2) % 2 at e
    rw [Int.add_emod, parity, parity, ← Int.add_emod,
        Int.add_emod ((N-c)^2), parity, parity, ← Int.add_emod ((N-c))] at e
    omega
  have big : N^2 < (N-a)^2+(N-b)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ N by omega) (show 0 ≤ N-2*(a+b)-1 by omega),
      sq_nonneg a, sq_nonneg b]
  have small : c+d < N := by
    by_contra! e
    nlinarith [mul_nonneg (sub_nonneg.mpr cc) (sub_nonneg.mpr dd),
      mul_self_le_mul_self (show 0 ≤ N-c+(N-d) by omega) (show N-c+(N-d) ≤ N by omega)]
  have t : 2*N*(a+b+2)-(a+b+2)^2 ≤ 2*N*(c+d)-(c+d)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ c+d-(a+b+2) by omega)
      (show 0 ≤ 2*N-(a+b+2)-(c+d) by omega)]
  nlinarith [sq_nonneg (a-b), mul_nonneg hc hd,
    mul_self_le_mul_self (show 0 ≤ a+b by omega) h]

/-- A short deficit vector is determined up to order by the squared distance. -/
theorem separate {N a b c d : ℕ}
    (hN : 960000000000 ≤ N) (hc : c ≤ N) (hd : d ≤ N) (h : a+b ≤ 2000000)
    (eq : norm N a b = norm N c d) : a = c ∧ b = d ∨ a = d ∧ b = c := by
  unfold norm at eq
  have eqsum : (a : ℤ)+b = (c : ℤ)+d := by
    rcases lt_trichotomy ((a : ℤ)+b) ((c : ℤ)+d) with hlt | he | hgt
    · exfalso
      exact larger (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hlt eq
    · exact he
    · exfalso
      exact larger (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hgt eq.symm
  have prod : ((a : ℤ)-c)*(a-d) = 0 := by
    have hb : (b : ℤ) = c + (d : ℤ) - a := by omega
    rw [hb] at eq
    nlinarith
  rcases mul_eq_zero.mp prod with he | he <;> omega

end RookScale

namespace RookScale

private lemma rank_sum {α : Type} (s : Finset α) {f : α → ℕ}
    (hf : Set.InjOn f s) : s.card * (s.card - 1) ≤ (∑ i ∈ s, f i) * 2 := by
  let t := s.image f
  let r := range s.card
  have eq : t.card = r.card := by simp [r, t, card_image_iff.mpr hf]
  have lo : (∑ x ∈ r \ t, x) ≤ (r \ t).card * s.card := by
    have e := sum_le_sum (s := r \ t) (f := id) (g := fun _ => s.card)
      (fun x hx => (mem_range.mp (mem_sdiff.mp hx).1).le)
    simpa using e
  have hi : (t \ r).card * s.card ≤ ∑ x ∈ t \ r, x := by
    have e := sum_le_sum (s := t \ r) (f := fun _ => s.card) (g := id)
      (fun x hx => Nat.le_of_not_lt (fun h => (mem_sdiff.mp hx).2 (mem_range.mpr h)))
    simpa using e
  rw [card_sdiff_comm eq] at hi
  have h1 := sum_sdiff (f := id) (show r ∩ t ⊆ r from inter_subset_left)
  have h2 := sum_sdiff (f := id) (show r ∩ t ⊆ t from inter_subset_right)
  rw [show r \ (r ∩ t) = r \ t by ext; simp] at h1
  rw [show t \ (r ∩ t) = t \ r by ext; simp] at h2
  have e : (∑ x ∈ r, x) ≤ (∑ x ∈ t, x) := by
    simp only [id_eq] at h1 h2
    omega
  unfold r t at e
  rw [sum_image hf] at e
  rw [← sum_range_id_mul_two]
  exact Nat.mul_le_mul_right _ e

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

def edge (i : Fin n) : ℕ := min (σ i).val (σ i).rev.val

def weight (i : Fin n) : ℕ := i.val + edge σ i

def near : Finset (Fin n) := univ.filter (fun i => weight σ i ≤ 2000000)

def pairs : Finset (Fin n × Fin n) :=
  ((near σ) ×ˢ (near σ)).filter (fun x => weight σ x.1 + weight σ x.2 ≤ 2000000)

lemma near_iff {i : Fin n} : i ∈ near σ ↔ weight σ i ≤ 2000000 := by simp [near]

lemma pairs_iff {i j : Fin n} : (i,j) ∈ pairs σ ↔ weight σ i + weight σ j ≤ 2000000 := by
  simp only [pairs, mem_filter, mem_product, near_iff]
  omega

lemma near_size : (near σ).card ≤ 2000001 := by
  rw [← card_range 2000001]
  refine card_le_card_of_injOn Fin.val (fun i hi => mem_range.mpr ?_) Fin.val_injective.injOn
  have h := (near_iff σ).mp hi
  unfold weight at h
  omega

lemma edge_inj (hn : 960000000001 ≤ n) (symm : ∀ i : Fin n, σ i.rev = (σ i).rev) :
    Set.InjOn (edge σ) (near σ) := by
  intro i hi j hj e
  have hi' := (near_iff σ).mp hi
  have hj' := (near_iff σ).mp hj
  unfold weight at hi' hj'
  have hne : i.rev ≠ j := by
    intro h
    have q := congrArg Fin.val h
    rw [Fin.val_rev] at q
    omega
  have hne' : (σ i).rev.val ≠ (σ j).val := by
    rw [← symm]
    exact fun h => hne (σ.injective (Fin.ext h))
  apply σ.injective
  apply Fin.ext
  unfold edge at e
  simp only [Fin.val_rev] at e hne'
  omega

theorem pair_budget (hn : 960000000001 ≤ n) (symm : ∀ i : Fin n, σ i.rev = (σ i).rev) :
    (pairs σ).card ≤ 1000002000001 := by
  let s := near σ
  have r := rank_sum s Fin.val_injective.injOn
  have c := rank_sum s (edge_inj σ hn symm)
  have wt : s.card * (s.card - 1) ≤ ∑ i ∈ s, weight σ i := by
    simp only [weight, sum_add_distrib]
    omega
  have row (i : Fin n) (hi : i ∈ s) :
      ((pairs σ).filter (fun p => p.1 = i)).card + weight σ i ≤ 2000001 := by
    have h := (near_iff σ).mp hi
    suffices ((pairs σ).filter (fun p => p.1 = i)).card ≤ (range (2000001 - weight σ i)).card by
      rw [card_range] at this
      omega
    refine card_le_card_of_injOn (fun p => p.2.val) ?_ ?_
    · rintro ⟨x,y⟩ hp
      have e := (pairs_iff σ).mp (mem_filter.mp hp).1
      have eq : x = i := (mem_filter.mp hp).2
      subst x
      change y.val ∈ range (2000001 - weight σ i)
      exact mem_range.mpr (by unfold weight at e ⊢; omega)
    · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu e
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hu).2.symm) (Fin.ext e)
  have bound := sum_le_sum row
  have fibers : (pairs σ).card = ∑ i ∈ s, ((pairs σ).filter (fun p => p.1 = i)).card :=
    card_eq_sum_card_fiberwise (f := Prod.fst) (fun p hp =>
      (mem_product.mp (mem_filter.mp hp).1).1)
  rw [sum_add_distrib, ← fibers, sum_const_nat (m := 2000001) (fun _ _ => rfl)] at bound
  have q : s.card * s.card ≤ s.card * (s.card - 1) + s.card := by
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  have gap := sq_nonneg ((s.card : ℤ) - 1000001)
  zify at bound wt q ⊢
  nlinarith

end RookScale

namespace RookScale

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

def label (i j : Fin n) : ℕ × ℕ := (i.val+j.val, edge σ i + edge σ j)

def oriented (p : Fin n × Fin n) : ℕ × ℕ :=
  if p.1 ≤ p.2 then label σ p.1 p.2 else (label σ p.1 p.2).swap

def catalog : Finset (ℕ × ℕ) :=
  (pairs σ).image (oriented σ) ∪ (near σ).image (fun i => (label σ i i).swap)

lemma catalog_size (hn : 960000000001 ≤ n) (hs : ∀ i : Fin n, σ i.rev = (σ i).rev) :
    (catalog σ).card ≤ 1000004000002 := by
  exact (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans (pair_budget σ hn hs)) (card_image_le.trans (near_size σ)))

lemma listed (i j : Fin n) (h : weight σ i + weight σ j ≤ 2000000) :
    label σ i j ∈ catalog σ ∧ (label σ i j).swap ∈ catalog σ := by
  have xy : oriented σ (i,j) ∈ catalog σ :=
    mem_union_left _ (mem_image_of_mem _ ((pairs_iff σ).mpr h))
  have yx : oriented σ (j,i) ∈ catalog σ :=
    mem_union_left _ (mem_image_of_mem _ ((pairs_iff σ).mpr (by omega)))
  have s : label σ j i = label σ i j := by simp [label, add_comm]
  rcases lt_trichotomy i j with lt | rfl | gt
  · simpa only [oriented, if_pos lt.le, if_neg lt.not_ge, s] using And.intro xy yx
  · refine ⟨by simpa [oriented] using xy, mem_union_right _ ?_⟩
    exact mem_image_of_mem (fun k => (label σ k k).swap) ((near_iff σ).mpr (by omega))
  · simpa only [oriented, if_pos gt.le, if_neg gt.not_ge, s] using And.intro yx xy

def colors : Finset ℤ :=
  (univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ) - p.2)^2 + ((σ p.1 : ℤ) - σ p.2)^2)

def colDef (i j : Fin n) : ℕ :=
  min ((σ i).val + (σ j).val) ((σ i).rev.val + (σ j).rev.val)

lemma col_sq (i j : Fin n) :
    ((σ i : ℤ) - (σ j).rev)^2 = (((n-1 : ℕ) : ℤ) - colDef σ i j)^2 := by
  unfold colDef
  rw [Fin.val_rev, Fin.val_rev]
  have hi := (σ i).isLt
  have hj := (σ j).isLt
  rcases le_total ((σ i).val + (σ j).val) (n - ((σ i).val + 1) + (n - ((σ j).val + 1))) with e | e
  · rw [min_eq_left e]
    exact (congrArg (fun x : ℤ => x^2) (show (σ i : ℤ) - ↑(n - ((σ j).val+1)) =
      -(((n-1 : ℕ) : ℤ) - ↑((σ i).val + (σ j).val)) by omega)).trans (neg_sq _)
  · rw [min_eq_right e]
    congr 1
    omega

theorem old_label (hn : 960000000001 ≤ n) (hs : ∀ i : Fin n, σ i.rev = (σ i).rev)
    {a b : ℕ} (h : a+b ≤ 2000000) (old : norm (n-1) a b ∈ colors σ) :
    (a,b) ∈ catalog σ := by
  obtain ⟨⟨i,v⟩, hm, he⟩ := mem_image.mp old
  have lt : i.val < v.val := (mem_filter.mp hm).2
  let j := v.rev
  have rv : j.rev = v := Fin.rev_rev v
  have hj : j.val = n - (v.val + 1) := Fin.val_rev v
  have hj' : σ v = (σ j).rev := by rw [← hs, rv]
  have row : ((i : ℤ) - v)^2 = (((n-1 : ℕ) : ℤ) - ↑(i.val+j.val))^2 := by
    rw [show (i : ℤ) - v = -(((n-1 : ℕ) : ℤ) - ↑(i.val+j.val)) by omega, neg_sq]
  change ((i : ℤ) - v)^2 + ((σ i : ℤ) - σ v)^2 = _ at he
  rw [hj', row, col_sq] at he
  have lo : colDef σ i j ≤ n-1 := by
    simp only [colDef, Fin.val_rev]
    have := (σ i).isLt
    have := (σ j).isLt
    omega
  have sep := separate (show 960000000000 ≤ n-1 by omega) (show i.val+j.val ≤ n-1 by omega) lo h he.symm
  have small : colDef σ i j ≤ 2000000 := by omega
  have split : colDef σ i j = edge σ i + edge σ j := by
    simp only [colDef, edge, Fin.val_rev] at small ⊢
    omega
  have w : weight σ i + weight σ j ≤ 2000000 := by unfold weight; omega
  obtain ⟨xy,yx⟩ := listed σ i j w
  rcases sep with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb,split]
    exact xy
  · rw [ha,hb,split]
    exact yx

end RookScale

namespace RookScale

def cells (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter (fun p => p.1.val + p.2.val < 1810000)

variable {n : ℕ}

lemma cells_iff {p : Fin n × Fin n} : p ∈ cells n ↔ p.1.val + p.2.val < 1810000 := by
  simp [cells]

private lemma triangle_sum (k : ℕ) : (∑ x ∈ range k, (k - x)) = k * k - k * (k-1) / 2 := by
  have eq : (∑ x ∈ range k, (k - x)) + (∑ x ∈ range k, x) = k * k := by
    rw [← sum_add_distrib, sum_const_nat (m := k) (fun i hi =>
      Nat.sub_add_cancel (mem_range.mp hi).le), card_range]
  rw [sum_range_id] at eq
  omega

lemma cells_size (hn : 960000000001 ≤ n) : (cells n).card = 1638050905000 := by
  have size (x : ℕ) (hx : x ∈ range 1810000) :
      ((cells n).filter (fun p => p.1.val = x)).card = 1810000 - x := by
    let s := (cells n).filter (fun p => p.1.val = x)
    have e : s.image (fun p => p.2.val) = range (1810000-x) := by
      ext y
      rw [mem_image, mem_range]
      constructor
      · rintro ⟨p,hp,rfl⟩
        have h := cells_iff.mp (mem_filter.mp hp).1
        have h' := (mem_filter.mp hp).2
        omega
      · intro h
        have hh := mem_range.mp hx
        exact ⟨(⟨x, by omega⟩, ⟨y, by omega⟩), mem_filter.mpr ⟨cells_iff.mpr
          (show x+y < 1810000 by omega), rfl⟩, rfl⟩
    have inj : Set.InjOn (fun p : Fin n × Fin n => p.2.val) s := by
      intro p hp q hq h
      exact Prod.ext (Fin.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)) (Fin.ext h)
    exact (card_image_iff.mpr inj).symm.trans ((congrArg Finset.card e).trans (card_range _))
  have fibers (k : ℕ) (hk : 1810000 ≤ k) : (cells n).card =
      ∑ x ∈ range k, ((cells n).filter (fun p => p.1.val = x)).card :=
    card_eq_sum_card_fiberwise (s := cells n) (t := range k) (f := fun p => p.1.val)
      (fun p hp => mem_range.mpr (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
        ((cells_iff.mp hp).trans_le hk)))
  have count := fibers 1810000 le_rfl
  have totals (k : ℕ) (S : ℕ → ℕ) (hh : ∀ x ∈ range k, S x = k - x) :
      (∑ x ∈ range k, S x) = k*k-k*(k-1)/2 :=
    (sum_congr rfl hh).trans (triangle_sum k)
  exact count.trans ((totals 1810000 _ size).trans (by decide))

def blocked (f : Fin n → Fin n) : Finset (Fin n × Fin n) :=
  (cells n).filter (fun p => p.2 = f p.1)

lemma blocked_size (f : Fin n → Fin n) : (blocked f).card ≤ 1810000 := by
  rw [← card_range 1810000]
  refine card_le_card_of_injOn (fun p => p.1.val) ?_ ?_
  · intro p hp
    exact mem_range.mpr (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
      (cells_iff.mp (mem_filter.mp hp).1))
  · intro p hp q hq h
    have e : p.1 = q.1 := Fin.ext h
    exact Prod.ext e ((mem_filter.mp hp).2.trans ((congrArg f e).trans (mem_filter.mp hq).2.symm))

variable (σ : Equiv.Perm (Fin n))

def tie (a b : Fin n) : Finset (Fin n × Fin n) :=
  (cells n).filter (fun p => p.1.val + a.val = p.2.val + (σ b).val)

lemma tie_size (a b : Fin n) : (tie σ a b).card ≤ 905000 := by
  rw [← card_range 905000]
  refine card_le_card_of_injOn (fun p => min p.1.val p.2.val) ?_ ?_
  · intro p hp
    have h := cells_iff.mp (mem_filter.mp hp).1
    exact mem_range.mpr (show min p.1.val p.2.val < 905000 by omega)
  · intro p hp q hq h
    have e := (mem_filter.mp hp).2
    have e' := (mem_filter.mp hq).2
    change min p.1.val p.2.val = min q.1.val q.2.val at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def offsets (a : Fin n) (p : Fin n × Fin n) : ℕ × ℕ :=
  (p.1.val+a.val, p.2.val+(σ a).val)

def used (a : Fin n) : Finset (Fin n × Fin n) :=
  (cells n).filter (fun p => offsets σ a p ∈ catalog σ)

lemma used_size (hn : 960000000001 ≤ n) (hs : ∀ i : Fin n, σ i.rev = (σ i).rev)
    (a : Fin n) : (used σ a).card ≤ 1000004000002 := by
  refine le_trans (card_le_card_of_injOn (offsets σ a) ?_ ?_) (catalog_size σ hn hs)
  · exact fun _ hp => (mem_filter.mp hp).2
  · intro p hp q hq he
    simp only [offsets, Prod.mk.injEq, Nat.add_right_cancel_iff] at he
    exact Prod.ext (Fin.ext he.1) (Fin.ext he.2)

def excluded (A : Finset (Fin n)) (a : Fin n) : Finset (Fin n × Fin n) :=
  blocked σ ∪ blocked (fun i => σ i.rev) ∪ used σ a ∪
    ((A.erase a).biUnion (tie σ a))

lemma clean_size (hn : 960000000001 ≤ n) (hs : ∀ i : Fin n, σ i.rev = (σ i).rev)
    {A : Finset (Fin n)} (hA : A.card = 10) (a : Fin n) (ha : a ∈ A) :
    638035139998 ≤ ((cells n) \ excluded σ A a).card := by
  have h : ((A.erase a).biUnion (tie σ a)).card ≤ 8145000 := by
    refine card_biUnion_le.trans ((sum_le_sum (s := A.erase a)
      (fun b _ => tie_size σ a b)).trans ?_)
    rw [sum_const_nat (m := 905000) (fun _ _ => rfl), card_erase_of_mem ha, hA]
  have cap : (excluded σ A a).card ≤ 1000015765002 := by
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add (blocked_size σ) (blocked_size _)))
        (used_size σ hn hs a))) h)
  have h' := card_sdiff_add_card_inter (cells n) (excluded σ A a)
  have sub : (cells n ∩ excluded σ A a).card ≤ (excluded σ A a).card :=
    card_le_card inter_subset_right
  rw [cells_size hn] at h'
  omega

theorem four (hn : 960000000001 ≤ n) (hs : ∀ i : Fin n, σ i.rev = (σ i).rev)
    {A : Finset (Fin n)} (hA : A.card = 10) :
    ∃ p ∈ cells n, 4 ≤ (A.filter (fun a => p ∉ excluded σ A a)).card := by
  let r := fun a p => p ∉ excluded σ A a
  have lo (a) (ha : a ∈ A) : 638035139998 ≤ ((cells n).bipartiteAbove r a).card := by
    simpa only [bipartiteAbove, r, sdiff_eq_filter] using clean_size σ hn hs hA a ha
  by_contra! bad
  have hi (p) (hp : p ∈ cells n) : (A.bipartiteBelow r p).card ≤ 3 :=
    Nat.le_of_lt_succ (bad p hp)
  have bound := card_mul_le_card_mul r lo hi
  rw [hA, cells_size hn] at bound
  omega

end RookScale

namespace RookScale

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

def hit (p : Fin n × Fin n) (a : Fin n) : ℤ :=
  norm (n-1) (p.1.val + a.val) (p.2.val + (σ a).val)

lemma placed (hn : 960000000001 ≤ n) (hs : ∀ i : Fin n, σ i.rev = (σ i).rev)
    {p : Fin n × Fin n} (hp : p ∈ cells n)
    (a : Fin n) (ha : a.val + (σ a).val ≤ 190000) :
    hit σ p a ∈ colors (σ * Equiv.swap p.1 (σ.symm p.2)) := by
  have h := cells_iff.mp hp
  have x : p.1.val < a.rev.val := by rw [Fin.val_rev]; omega
  have y : p.2.val < (σ a).rev.val := by rw [Fin.val_rev]; omega
  have ne : a.rev ≠ σ.symm p.2 := by
    intro e
    have hh := congrArg σ e
    rw [hs, σ.apply_symm_apply] at hh
    exact y.ne (congrArg Fin.val hh.symm)
  have lt : p.1 < a.rev := x
  refine mem_image.mpr ⟨(p.1,a.rev), mem_filter.mpr ⟨mem_univ _,lt⟩, ?_⟩
  change ((p.1 : ℤ) - a.rev)^2 +
    ((σ (Equiv.swap p.1 (σ.symm p.2) p.1) : ℤ) -
      σ (Equiv.swap p.1 (σ.symm p.2) a.rev))^2 = hit σ p a
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne lt.ne' ne, σ.apply_symm_apply, hs]
  have e (u v : Fin n) : (u : ℤ) - v.rev = -(((n-1 : ℕ) : ℤ) - ↑(u.val + v.val)) := by
    rw [Fin.val_rev]
    omega
  rw [e, e, neg_sq, neg_sq]
  rfl

theorem gain (hn : 960000000001 ≤ n) (hs : ∀ i : Fin n, σ i.rev = (σ i).rev)
    {A : Finset (Fin n)} (hA : A.card = 10) (close : ∀ a ∈ A, a.val + (σ a).val ≤ 190000) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card := by
  obtain ⟨p,hp,hg⟩ := four σ hn hs hA
  let G := A.filter (fun a => p ∉ excluded σ A a)
  let x := p.1
  let y := σ.symm p.2
  have hy : σ y = p.2 := σ.apply_symm_apply p.2
  have h := cells_iff.mp hp
  have nonempty : G.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) hg)
  obtain ⟨a,ha⟩ := nonempty
  have ok := (mem_filter.mp ha).2
  have ne : x ≠ y := by
    intro e
    apply ok
    exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨hp, by change p.2 = σ x; rw [e,hy]⟩)))
  have notRev : x.rev ≠ y := by
    intro e
    apply ok
    exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨hp, by change p.2 = σ x.rev; rw [e,hy]⟩)))
  refine ⟨x, y, ne, ?_, ?_⟩
  · intro i hi
    rcases hi with hix | hiy
    · subst i
      refine not_or.mpr ⟨?_, notRev⟩
      intro e
      have z := congrArg Fin.val e
      rw [Fin.val_rev] at z
      unfold x at z
      omega
    · subst i
      refine not_or.mpr ⟨?_, ?_⟩
      · intro e
        apply notRev
        rw [← e, Fin.rev_rev]
      · intro e
        have z := congrArg σ e
        rw [hs,hy] at z
        have e' := congrArg Fin.val z
        rw [Fin.val_rev] at e'
        omega
  · have bound (b : Fin n) (hb : b ∈ G) :
        p.1.val + b.val + (p.2.val + (σ b).val) ≤ 2000000 := by
      have w := close b (mem_filter.mp hb).1
      omega
    have inj : Set.InjOn (hit σ p) G := by
      intro b hb c hc he
      have bc := bound c hc
      have e := separate (show 960000000000 ≤ n-1 by omega)
        (show p.1.val + c.val ≤ n-1 by omega)
        (show p.2.val + (σ c).val ≤ n-1 by omega) (bound b hb) he
      rcases e with ⟨e,_⟩ | ⟨e,_⟩
      · exact Fin.ext (Nat.add_left_cancel e)
      · by_contra neq
        apply (mem_filter.mp hb).2
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨c, mem_erase.mpr ⟨Ne.symm neq, (mem_filter.mp hc).1⟩, mem_filter.mpr ⟨hp,e⟩⟩)
    refine le_trans hg (card_le_card_of_injOn (hit σ p) ?_ inj)
    intro b hb
    refine mem_sdiff.mpr ⟨placed σ hn hs hp b (close b (mem_filter.mp hb).1), ?_⟩
    intro old
    apply (mem_filter.mp hb).2
    exact mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨hp, old_label σ hn hs (bound b hb) old⟩))

end RookScale

namespace RookScale

-- Three-loss argument by @mathceo, with the reversal identity from @perturbedmuffin.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a320574.R1.H2.R1.lean (via LTS Wiki)
private lemma loss_pair_cover {α β : Type*} (D : α → α → β)
    (g : α → α) (x y : α) (c : β)
    (hg : Function.Involutive g)
    (hsym : ∀ a b, D a b = D b a)
    (hinv : ∀ a b, D (g a) (g b) = D a b)
    (hsep : ∀ a, (a = x ∨ a = y) → ¬ (g a = x ∨ g a = y))
    (hcover : ∀ a b, a ≠ b → D a b = c →
      (a = x ∨ a = y) ∨ (b = x ∨ b = y))
    (hreal : ∃ a b, a ≠ b ∧ D a b = c) :
    c = D x (g x) ∨ c = D y (g y) ∨ c = D x (g y) := by
  have hcross : D y (g x) = D x (g y) := by
    simpa only [hg x, hsym (g y) x] using (hinv y (g x)).symm
  have forward (a b : α) (hab : a ≠ b) (h : D a b = c)
      (ha : a = x ∨ a = y) :
      c = D x (g x) ∨ c = D y (g y) ∨ c = D x (g y) := by
    have hne : g a ≠ g b := by
      intro e
      apply hab
      simpa only [hg a, hg b] using congrArg g e
    have hgb := (hcover (g a) (g b) hne ((hinv a b).trans h)).resolve_left (hsep a ha)
    have hb : b = g x ∨ b = g y := by
      rcases hgb with hx | hy
      · exact Or.inl (by simpa only [hg b] using congrArg g hx)
      · exact Or.inr (by simpa only [hg b] using congrArg g hy)
    rcases ha with hx | hy <;> rcases hb with hbx | hby
    · exact Or.inl (by simpa only [hx, hbx] using h.symm)
    · exact Or.inr (Or.inr (by simpa only [hx, hby] using h.symm))
    · have hc : c = D y (g x) := by simpa only [hy, hbx] using h.symm
      exact Or.inr (Or.inr (hc.trans hcross))
    · exact Or.inr (Or.inl (by simpa only [hy, hby] using h.symm))
  obtain ⟨a, b, hab, h⟩ := hreal
  rcases hcover a b hab h with ha | hb
  · exact forward a b hab h ha
  · exact forward b a (Ne.symm hab) ((hsym b a).trans h) hb

-- Squared difference under reversal, from R1 by @perturbedmuffin.
private lemma revDiffSq {n : ℕ} (a b : Fin n) :
    ((a.rev : ℤ) - b.rev)^2 = ((a : ℤ) - b)^2 := by
  have h (j : Fin n) : ((j.rev : ℕ) : ℤ) = (n : ℤ) - 1 - (j : ℤ) := by
    have hsum : (j.rev : ℕ) + (j : ℕ) + 1 = n := by
      rw [Fin.val_rev]
      have := j.isLt
      omega
    omega
  change (((a.rev : ℕ) : ℤ) - ((b.rev : ℕ) : ℤ))^2 = _
  rw [h, h]
  ring

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

theorem upgrade (hcomm : ∀ i : Fin n, σ i.rev = (σ i).rev)
    (x y : Fin n) (hsep : ∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y))
    (hgain : 4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card) :
    ∃ τ : Equiv.Perm (Fin n), (colors σ).card < (colors τ).card := by
  let τ := σ * Equiv.swap x y
  refine ⟨τ, ?_⟩
  let D := fun a b : Fin n => ((a : ℤ) - b)^2 + ((σ a : ℤ) - σ b)^2
  have hsym (a b : Fin n) : D a b = D b a := by dsimp [D]; ring
  have hinv (a b : Fin n) : D a.rev b.rev = D a b := by
    dsimp only [D]
    rw [hcomm, hcomm, revDiffSq, revDiffSq]
  have lost : colors σ \ colors τ ⊆ {D x x.rev, D y y.rev, D x y.rev} := by
    intro c hc
    obtain ⟨hc, hnc⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨⟨i,j⟩, hlt, he⟩ := Finset.mem_image.mp hc
    have hij : i < j := (Finset.mem_filter.mp hlt).2
    have keep (a b : Fin n) (hab : a < b) (eq : D a b = c) :
        (a = x ∨ a = y) ∨ (b = x ∨ b = y) := by
      by_contra! bad
      apply hnc
      refine Finset.mem_image.mpr ⟨(a,b), by simp [hab], ?_⟩
      change ((a : ℤ) - b)^2 +
        ((σ (Equiv.swap x y a) : ℤ) - σ (Equiv.swap x y b))^2 = c
      rw [Equiv.swap_apply_of_ne_of_ne bad.1.1 bad.1.2,
        Equiv.swap_apply_of_ne_of_ne bad.2.1 bad.2.2]
      exact eq
    have cover (a b : Fin n) (hab : a ≠ b) (eq : D a b = c) :
        (a = x ∨ a = y) ∨ (b = x ∨ b = y) := by
      rcases lt_or_gt_of_ne hab with lt | gt
      · exact keep a b lt eq
      · exact (keep b a gt ((hsym b a).trans eq)).symm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact loss_pair_cover D Fin.rev x y c Fin.rev_rev hsym hinv hsep cover ⟨i,j,hij.ne,he⟩
  have loss : (colors σ \ colors τ).card ≤ 3 := by
    apply (Finset.card_le_card lost).trans
    refine (Finset.card_insert_le _ _).trans ?_
    exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))
  change 4 ≤ (colors τ \ colors σ).card at hgain
  have a := Finset.card_sdiff_add_card_inter (colors σ) (colors τ)
  have b := Finset.card_sdiff_add_card_inter (colors τ) (colors σ)
  rw [Finset.inter_comm] at b
  omega

lemma reflected : colors (Fin.revPerm * σ) = colors σ := by
  unfold colors
  apply image_congr
  intro p _
  change ((p.1 : ℤ) - p.2)^2 + (((σ p.1).rev : ℤ) - (σ p.2).rev)^2 = _
  rw [revDiffSq]

lemma sparse (hn : 960000000001 ≤ n) (hs : ∀ i : Fin n, σ i.rev = (σ i).rev)
    (best : ∀ τ : Equiv.Perm (Fin n), (colors τ).card ≤ (colors σ).card) :
    (univ.filter (fun i : Fin n => i.val + (σ i).val ≤ 190000)).card ≤ 9 := by
  by_contra! big
  obtain ⟨A,sub,hA⟩ := exists_subset_card_eq (show 10 ≤ _ from big)
  obtain ⟨x,y,_,sep,g⟩ := gain σ hn hs hA (fun i hi => (mem_filter.mp (sub hi)).2)
  obtain ⟨τ,ht⟩ := upgrade σ hs x y sep g
  exact (best τ).not_gt ht

/-- On a symmetric optimum neither of the two top corners has ten anchors.
The half-turn identifies the other two corners with these. -/
theorem corners (hn : 960000000001 ≤ n) (hσ : Fin.revPerm * σ * Fin.revPerm = σ)
    (best : ∀ τ : Equiv.Perm (Fin n), (colors τ).card ≤ (colors σ).card) :
    (univ.filter (fun i : Fin n => i.val + (σ i).val ≤ 190000)).card ≤ 9 ∧
    (univ.filter (fun i : Fin n => i.val + (σ i).rev.val ≤ 190000)).card ≤ 9 := by
  have hs (i : Fin n) : σ i.rev = (σ i).rev := by
    have e := DFunLike.congr_fun hσ i.rev
    change (σ i.rev.rev).rev = σ i.rev at e
    rw [Fin.rev_rev] at e
    exact e.symm
  have hr := sparse (Fin.revPerm * σ) hn (fun i => congrArg Fin.rev (hs i))
    (by rw [reflected]; exact best)
  have flip (i : Fin n) : (Fin.revPerm * σ : Equiv.Perm (Fin n)) i = (σ i).rev := rfl
  simp only [flip] at hr
  exact ⟨sparse σ hn hs best, hr⟩

end RookScale

namespace RookScale

variable {n : ℕ}

def strip (k : ℕ) (p : Fin n × Fin n) := (p.1.val + k - p.2.val) / 4000

def step (p q : Fin n × Fin n) := (p.1.val - q.1.val, q.2.val - p.2.val)

def chords (m t : ℕ) :=
  let C := range m ×ˢ range t
  C.image (fun p => (p.1,p.1+p.2+1)) ∪ C.image (fun p => (p.1+p.2+1,p.1))

lemma chord_card (m t : ℕ) : (chords m t).card ≤ m*t + m*t := by
  have h : (range m ×ˢ range t).card = m*t := by rw [card_product,card_range,card_range]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans h.le)
    (card_image_le.trans h.le))

lemma chord_mem {a b m t : ℕ} (ha : a < m) (hb : b < m)
    (ne : a ≠ b) (f : a ≤ b + t) (g : b ≤ a + t) : (a,b) ∈ chords m t := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact mem_union_left _ (mem_image.mpr ⟨(a,b-a-1),mem_product.mpr
      ⟨mem_range.mpr ha,mem_range.mpr (show b-a-1 < t by omega)⟩,
      Prod.ext rfl (show a+(b-a-1)+1 = b by omega)⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨(b,a-b-1),mem_product.mpr
      ⟨mem_range.mpr hb,mem_range.mpr (show a-b-1 < t by omega)⟩,
      Prod.ext (show b+(a-b-1)+1 = a by omega) rfl⟩)

/-- Keep one point in each half of each strip. Encode all others by short chords. -/
theorem arc_bound (k : ℕ) (hk : 10000 ≤ k) (S : Finset (Fin n × Fin n))
    (box : ∀ p ∈ S, p.1.val < k ∧ p.2.val < k)
    (anti : ∀ p ∈ S, ∀ q ∈ S, p.1.val ≤ q.1.val →
      p = q ∨ q.2.val < p.2.val)
    (m : ℕ) (hm : m = 4000)
    (side : Fin n × Fin n → Bool)
    (narrow : ∀ p ∈ S, ∀ q ∈ S, q.1.val < p.1.val → side q = side p →
      p.1.val - q.1.val < 4000 → q.2.val - p.2.val < 4000 →
      step p q ∈ chords m (k/14000000))
    (unique : ∀ p ∈ S, ∀ q ∈ S, ∀ u ∈ S, ∀ v ∈ S,
      q.1.val < p.1.val → v.1.val < u.1.val → step p q = step u v → p = u) :
    550 * S.card ≤ k := by
  classical
  let key := fun p => (strip k p,side p)
  let T := S.filter fun p => ∃ q ∈ S, q.1.val < p.1.val ∧ key q = key p
  have small : (S \ T).card ≤ (range (2*k/4000+1) ×ˢ (univ : Finset Bool)).card := by
    refine card_le_card_of_injOn key ?_ ?_
    · intro p hp
      have b := box p (mem_sdiff.mp hp).1
      have r : strip k p < 2*k/4000+1 := by unfold strip; omega
      exact mem_product.mpr ⟨mem_range.mpr r,mem_univ _⟩
    · intro p hp q hq e
      obtain ⟨ps,pn⟩ := mem_sdiff.mp hp
      obtain ⟨qs,qn⟩ := mem_sdiff.mp hq
      rcases lt_trichotomy p.1.val q.1.val with lt | eq | gt
      · exact (qn (mem_filter.mpr ⟨qs,p,ps,lt,e⟩)).elim
      · rcases anti p ps q qs eq.le with h | h
        · exact h
        · rcases anti q qs p ps eq.ge with j | j
          · exact j.symm
          · omega
      · exact (pn (mem_filter.mpr ⟨ps,q,qs,gt,e.symm⟩)).elim
  rw [card_product, card_range, card_univ, Fintype.card_bool] at small
  have pick (p) (hp : p ∈ T) : ∃ q ∈ S, q.1.val < p.1.val ∧ key q = key p :=
    (mem_filter.mp hp).2
  choose! g hg hx hs using pick
  have more : T.card ≤ (chords m (k/14000000)).card := by
    refine card_le_card_of_injOn (fun p => step p (g p)) ?_ ?_
    · intro p hp
      have ps := (mem_filter.mp hp).1
      have h := hx p hp
      have e : strip k (g p) = strip k p := congrArg Prod.fst (hs p hp)
      have e2 : side (g p) = side p := congrArg Prod.snd (hs p hp)
      have d := (anti _ (hg p hp) _ ps h.le).resolve_left
        (fun eq => h.ne (congrArg (fun a => a.1.val) eq))
      have i := box p ps
      have j := box _ (hg p hp)
      unfold strip at e
      have dx : p.1.val - (g p).1.val < 4000 := by omega
      have dy : (g p).2.val - p.2.val < 4000 := by omega
      exact narrow p ps _ (hg p hp) h e2 dx dy
    · intro p hp u hu e
      exact unique p (mem_filter.mp hp).1 _ (hg p hp) u (mem_filter.mp hu).1 _
        (hg u hu) (hx p hp) (hx u hu) e
  have bound := more.trans (chord_card _ _)
  rw [hm] at bound
  have sub : T ⊆ S := filter_subset _ _
  rw [card_sdiff_of_subset sub] at small
  omega

end RookScale

namespace RookScale

variable {n : ℕ}

def radius (X Y : ℤ) (p : Fin n × Fin n) :=
  (X - p.1.val)^2 + (Y - p.2.val)^2

lemma arc_order {X Y : ℤ} {p q : Fin n × Fin n}
    (h : radius X Y p = radius X Y q)
    (xq : (q.1.val : ℤ) ≤ X) (yq : (q.2.val : ℤ) ≤ Y)
    (e : p.1.val ≤ q.1.val) : p = q ∨ q.2.val < p.2.val := by
  by_cases d : q.2.val < p.2.val
  · exact .inr d
  have a : 0 ≤ X - q.1.val := by omega
  have b : 0 ≤ Y - q.2.val := by omega
  unfold radius at h
  left
  apply Prod.ext <;> apply Fin.ext
  · by_contra ne
    nlinarith [mul_self_lt_mul_self a (show X - q.1.val < X - p.1.val by omega),
      mul_self_le_mul_self b (show Y - q.2.val ≤ Y - p.2.val by omega)]
  · by_contra ne
    nlinarith [mul_self_le_mul_self a (show X - q.1.val ≤ X - p.1.val by omega),
      mul_self_lt_mul_self b (show Y - q.2.val < Y - p.2.val by omega)]

lemma translate {X Y : ℤ} {p q : Fin n × Fin n} {a b : ℕ}
    (h : radius X Y p = radius X Y q) (hx : q.1.val < p.1.val)
    (hy : p.2.val < q.2.val) (e : step p q = (a,b)) :
    2*((X-p.1.val)*a - (Y-p.2.val)*b) + (a:ℤ)^2 + (b:ℤ)^2 = 0 := by
  obtain ⟨e1,e2⟩ := Prod.mk.inj e
  change p.1.val - q.1.val = a at e1
  change q.2.val - p.2.val = b at e2
  have dx : (q.1.val : ℤ) = p.1.val - (a:ℤ) := by omega
  have dy : (q.2.val : ℤ) = p.2.val + (b:ℤ) := by omega
  unfold radius at h
  rw [dx, dy] at h
  linarith only [h]

/-- Coordinate differences on a distant arc agree to within k / 14000000. -/
lemma angle {N : ℤ} {k a b : ℕ} {x y : ℤ}
    (hn : 960000000000 ≤ N)
    (xlo : N - 17*k ≤ x) (xhi : x + a ≤ N)
    (ylo : N - 17*k ≤ y - b) (yhi : y ≤ N)
    (pa : a < 4000) (pb : b < 4000)
    (e : 2*(x*a-y*b) + (a:ℤ)^2 + (b:ℤ)^2 = 0) :
    a ≤ b + k/14000000 ∧ b ≤ a + k/14000000 := by
  have r : (x + (x+a)) * a = (y + (y-b)) * b := by linarith only [e]
  have d (u v : ℕ) (hu : u < 4000)
      (w : 2 * N * ((u:ℤ)-v) ≤ 34*(k:ℤ)*u) : u ≤ v + k/14000000 := by
    by_cases lt : u ≤ v
    · omega
    have e1 := mul_le_mul_of_nonneg_right hn (show 0 ≤ (u:ℤ)-v by omega)
    have e2 := mul_le_mul_of_nonneg_left (show (u:ℤ) ≤ 4000 by omega)
      (show 0 ≤ (k:ℤ) by omega)
    have h : 14000000*((u:ℤ)-v) ≤ k := by linarith only [w,e1,e2,show 0 ≤ (k:ℤ) by omega]
    omega
  constructor
  · apply d a b pa
    linarith only [r,
      mul_le_mul_of_nonneg_right (show 2*N - 34*k ≤ x + (x+a) by omega) (Int.natCast_nonneg a),
      mul_le_mul_of_nonneg_right (show y + (y-b) ≤ 2*N by omega) (Int.natCast_nonneg b)]
  · apply d b a pb
    linarith only [r,
      mul_le_mul_of_nonneg_right (show 2*N - 34*k ≤ y + (y-b) by omega) (Int.natCast_nonneg b),
      mul_le_mul_of_nonneg_right (show x + (x+a) ≤ 2*N by omega) (Int.natCast_nonneg a)]

def half (X Y : ℤ) (p : Fin n × Fin n) : Bool :=
  decide (X-p.1.val ≤ Y-p.2.val)

lemma off_diag {X Y : ℤ} {p q : Fin n × Fin n} (hx : q.1.val < p.1.val)
    (hy : p.2.val < q.2.val) (eq : radius X Y p = radius X Y q)
    (hh : half X Y q = half X Y p) :
    p.1.val - q.1.val ≠ q.2.val - p.2.val := by
  intro e
  let a := p.1.val - q.1.val
  have t := translate (a:=a) (b:=a) eq hx hy (Prod.ext rfl e.symm)
  have ne : (a:ℤ) ≠ 0 := by unfold a; omega
  have zero : (X - p.1.val + a - (Y - p.2.val)) * (a:ℤ) = 0 := by
    linarith only [t]
  have w := (mul_eq_zero.mp zero).resolve_right ne
  unfold a at w
  have g : half X Y p = true := decide_eq_true (by omega : X-p.1.val ≤ Y-p.2.val)
  have r : X-q.1.val ≤ Y-q.2.val := of_decide_eq_true (hh.trans g)
  omega

theorem single_circle (N X Y c : ℤ) (k : ℕ) (hk : 10000 ≤ k)
    (hn : 960000000000 ≤ N)
    (ax : N-16*k ≤ X) (bx : X ≤ N) (ay : N-16*k ≤ Y) (by' : Y ≤ N)
    (hx : (k:ℤ) ≤ X) (hy : (k:ℤ) ≤ Y)
    (S : Finset (Fin n × Fin n)) (box : ∀ p ∈ S, p.1.val < k ∧ p.2.val < k)
    (same : ∀ p ∈ S, radius X Y p = c) : 550 * S.card ≤ k := by
  have anti (p) (hp : p ∈ S) (q) (hq : q ∈ S) (h : p.1.val ≤ q.1.val) :
      p = q ∨ q.2.val < p.2.val := by
    have := box q hq
    exact arc_order ((same p hp).trans (same q hq).symm) (by omega) (by omega) h
  have down (p) (hp : p ∈ S) (q) (hq : q ∈ S) (h : p.1.val < q.1.val) :
      q.2.val < p.2.val := (anti p hp q hq h.le).resolve_left
    (fun e => h.ne (congrArg (fun a => a.1.val) e))
  have narrow (m : ℕ) (hm : m = 4000) (p) (hp : p ∈ S) (q) (hq : q ∈ S)
      (h : q.1.val < p.1.val) (he : half X Y q = half X Y p)
      (pa : p.1.val - q.1.val < 4000) (pb : q.2.val - p.2.val < 4000) :
      step p q ∈ chords m (k/14000000) := by
    have ps := box p hp
    have qs := box q hq
    have r := down q hq p hp h
    have e := (same p hp).trans (same q hq).symm
    have t := translate (a:=p.1.val-q.1.val) (b:=q.2.val-p.2.val) e h r rfl
    have b := angle (k:=k) hn (by omega) (by omega) (by omega) (by omega) pa pb t
    exact chord_mem (pa.trans_le hm.ge) (pb.trans_le hm.ge) (off_diag h r e he) b.1 b.2
  obtain ⟨m,hm⟩ := (show ∃ m : ℕ, m = 4000 from ⟨4000,rfl⟩)
  apply arc_bound k hk S box anti m hm (half X Y) (narrow m hm)
  intro p hp q hq u hu v hv h1 h2 e
  let a := p.1.val - q.1.val
  let b := q.2.val - p.2.val
  have one := translate (a:=a) (b:=b) ((same p hp).trans (same q hq).symm)
    h1 (down q hq p hp h1) rfl
  have two := translate (a:=a) (b:=b) ((same u hu).trans (same v hv).symm)
    h2 (down v hv u hu h2) e.symm
  have pa : 0 < (a:ℤ) := by unfold a; omega
  have pb : 0 ≤ (b:ℤ) := by omega
  rcases lt_trichotomy p.1.val u.1.val with lt | eq | gt
  · have d := down p hp u hu lt
    exfalso
    linarith only [one,two,mul_pos (show 0 < (u.1.val:ℤ)-p.1.val by omega) pa,
      mul_nonneg (show 0 ≤ (p.2.val:ℤ)-u.2.val by omega) pb]
  · rcases anti p hp u hu eq.le with r | r
    · exact r
    · rcases anti u hu p hp eq.ge with t | t
      · exact t.symm
      · omega
  · have d := down u hu p hp gt
    exfalso
    linarith only [one,two,mul_pos (show 0 < (p.1.val:ℤ)-u.1.val by omega) pa,
      mul_nonneg (show 0 ≤ (u.2.val:ℤ)-p.2.val by omega) pb]

end RookScale

namespace RookScale

/-- The deficit in a squared coordinate when its length drops from N to N-x. -/
def cost (N x : ℤ) := N^2 - (N-x)^2

lemma cost_mono {N x y : ℤ} (xy : x ≤ y) (yn : y ≤ N) :
    cost N x ≤ cost N y := by
  unfold cost
  linarith only [mul_self_le_mul_self (show 0 ≤ N-y by omega) (show N-y ≤ N-x by omega)]

lemma cost_lower {N x : ℤ} (p : 0 ≤ x) (h : x ≤ N) : N*x ≤ cost N x := by
  unfold cost
  linarith only [mul_nonneg p (sub_nonneg.mpr h)]

lemma cost_add {N x y : ℤ} (px : 0 ≤ x) (py : 0 ≤ y) (h : x+y ≤ N) :
    2 * (cost N x + cost N y) ≤ 3 * cost N (x+y) := by
  unfold cost
  linarith only [sq_nonneg (x-y), mul_nonneg (add_nonneg px py) (sub_nonneg.mpr h)]

lemma cost_move {N x y : ℤ} (px : 0 ≤ x) (py : 0 ≤ y) :
    cost N (y+x) ≤ cost N x + 2*N*y := by
  unfold cost
  linarith only [mul_nonneg px py, sq_nonneg y]

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

def fee (i : Fin n) : ℤ :=
  cost (n-1 : ℕ) i.val + cost (n-1 : ℕ) (edge σ i)

def band (k : ℕ) : Finset (Fin n) :=
  univ.filter fun i => fee σ i ≤ 16 * ((n-1 : ℕ):ℤ) * k

lemma fee_lower (i : Fin n) :
    ((n-1 : ℕ):ℤ) * (i.val + (edge σ i:ℤ)) ≤ fee σ i := by
  have b : edge σ i ≤ n-1 := by unfold edge; omega
  unfold fee
  rw [mul_add]
  exact add_le_add (cost_lower (by omega) (by omega)) (cost_lower (by omega) (by omega))

def old (i j : Fin n) := norm (n-1) (i.val+j.val) (colDef σ i j)

lemma old_swap (i j : Fin n) : old σ i j = old σ j i := by
  simp only [old, colDef, add_comm]

lemma present (hs : ∀ i : Fin n, σ i.rev = (σ i).rev) {c : ℤ} (hc : c ∈ colors σ) :
    ∃ i j : Fin n, i.val + j.val ≤ n-1 ∧ old σ i j = c := by
  obtain ⟨⟨i,v⟩, hm, he⟩ := mem_image.mp hc
  have lt : i.val < v.val := (mem_filter.mp hm).2
  let j := v.rev
  have rv : j.rev = v := Fin.rev_rev v
  have hj : j.val = n - (v.val + 1) := Fin.val_rev v
  have hj' : σ v = (σ j).rev := by rw [← hs, rv]
  have row : ((i : ℤ) - v)^2 = (((n-1 : ℕ) : ℤ) - ↑(i.val+j.val))^2 := by
    rw [show (i : ℤ) - v = -(((n-1 : ℕ) : ℤ) - ↑(i.val+j.val)) by omega, neg_sq]
  change ((i : ℤ) - v)^2 + ((σ i : ℤ) - σ v)^2 = _ at he
  rw [hj', row, col_sq] at he
  exact ⟨i,j,by omega,he⟩

lemma endpoint (i j : Fin n) (b : i.val + j.val ≤ n-1) :
    2 * (fee σ i + fee σ j) ≤ 3 * (2 * ((n-1 : ℕ):ℤ)^2 - old σ i j) ∧
    ((n-1 : ℕ):ℤ) * ((i.val:ℤ) + j.val) ≤ 2 * ((n-1 : ℕ):ℤ)^2 - old σ i j := by
  have upper : colDef σ i j ≤ n-1 := by
    simp only [colDef, Fin.val_rev]
    omega
  have lower : edge σ i + edge σ j ≤ colDef σ i j := by unfold edge colDef; omega
  let N : ℤ := (n-1 : ℕ)
  have e : 2 * N^2 - old σ i j =
      cost N ((i.val:ℤ)+j.val) + cost N (colDef σ i j) := by
    unfold old norm cost N
    rw [Nat.cast_add]
    ring
  rw [e]
  constructor
  · have one := cost_add (N:=N) (x:=i.val) (y:=j.val) (by omega) (by omega)
      (by unfold N; omega)
    have two := cost_add (N:=N) (x:=edge σ i) (y:=edge σ j) (by omega) (by omega)
      (by unfold N; omega)
    have three := cost_mono (N:=N) (x:=(edge σ i:ℤ)+edge σ j) (y:=colDef σ i j)
      (by omega) (by unfold N; omega)
    unfold fee
    linarith only [one,two,three]
  · refine le_add_of_le_of_nonneg (cost_lower (by omega) (by omega)) ?_
    exact (show 0 ≤ N * colDef σ i j from mul_nonneg (by unfold N; omega)
      (by omega)).trans (cost_lower (by omega) (by unfold N; omega))

end RookScale

namespace RookScale

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

/-- List distances having an endpoint below the preceding cutoff. -/
def inventory (k : ℕ) : Finset ℤ :=
  ((band σ (k-1)) ×ˢ (univ.filter fun j : Fin n => j.val < 21*k)).image
    (fun q => old σ q.1 q.2)

lemma inventory_size {k : ℕ} (h : (band σ (k-1)).card ≤ 18) :
    (inventory σ k).card ≤ 378*k := by
  have cap : (univ.filter fun j : Fin n => j.val < 21*k).card ≤ 21*k := by
    refine le_trans (card_le_card_of_injOn (t:=range (21*k)) Fin.val ?_ Fin.val_injective.injOn)
      (card_range _).le
    exact fun j hj => mem_range.mpr (mem_filter.mp hj).2
  unfold inventory
  refine card_image_le.trans ?_
  rw [card_product]
  exact (Nat.mul_le_mul h cap).trans (by omega)

lemma covers (hn : 1 < n) (hs : ∀ i : Fin n, σ i.rev = (σ i).rev)
    {k : ℕ} (hk : 16 ≤ k) {c : ℤ} (hc : c ∈ colors σ)
    (nearby : 2 * ((n-1 : ℕ):ℤ)^2 - c ≤ 20 * ((n-1 : ℕ):ℤ) * k) :
    c ∈ inventory σ k := by
  obtain ⟨i,j,b,rfl⟩ := present σ hs hc
  obtain ⟨e,u⟩ := endpoint σ i j b
  let N : ℤ := (n-1 : ℕ)
  have pos : 0 < N := by unfold N; omega
  have r : (i.val:ℤ) + j.val ≤ 20*k := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [u,nearby]
  have t : i ∈ band σ (k-1) ∨ j ∈ band σ (k-1) := by
    simp only [band,mem_filter,mem_univ,true_and]
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    by_contra! f
    linarith only [e,nearby,f.1,f.2,mul_nonneg pos.le (show 0 ≤ (k:ℤ)-16 by omega)]
  rcases t with a | a
  · exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨a,mem_filter.mpr
      ⟨mem_univ _,show j.val < 21*k by omega⟩⟩,rfl⟩
  · exact mem_image.mpr ⟨(j,i),mem_product.mpr ⟨a,mem_filter.mpr
      ⟨mem_univ _,show i.val < 21*k by omega⟩⟩,old_swap σ j i⟩

def quadrant (k : ℕ) :=
  (band σ k).filter fun i => (σ i).val ≤ (σ i).rev.val

lemma anchor_fee {k : ℕ} {a : Fin n} (ha : a ∈ quadrant σ k) :
    cost (n-1 : ℕ) a.val + cost (n-1 : ℕ) (σ a).val ≤ 16 * ((n-1 : ℕ):ℤ) * k := by
  obtain ⟨m,h⟩ := mem_filter.mp ha
  have v := (mem_filter.mp m).2
  unfold fee edge at v
  rwa [min_eq_left h] at v

lemma shifted {k : ℕ} {a : Fin n} (ha : a ∈ quadrant σ k)
    {p : Fin n × Fin n} (hp : p.1.val < k ∧ p.2.val < k) :
    2 * ((n-1 : ℕ):ℤ)^2 - hit σ p a ≤ 20 * ((n-1 : ℕ):ℤ) * k := by
  let N : ℤ := (n-1 : ℕ)
  have t := anchor_fee σ ha
  have r := cost_move (N:=N) (x:=a.val) (y:=p.1.val) (by omega) (by omega)
  have c := cost_move (N:=N) (x:=(σ a).val) (y:=p.2.val) (by omega) (by omega)
  have b := mul_le_mul_of_nonneg_left (show (p.1.val:ℤ) + p.2.val ≤ 2*k by omega)
    (show 0 ≤ N by unfold N; omega)
  unfold hit norm
  rw [Nat.cast_add,Nat.cast_add]
  unfold cost at t r c
  linarith only [t,r,c,b]

end RookScale

namespace RookScale

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

lemma short_row (hn : 1000 ≤ n) (i : Fin n) (hi : i.val < 19) :
    i ∈ band σ ((n-1)/20+1) := by
  let N : ℤ := (n-1 : ℕ)
  let m : ℤ := ((n-1)/20+1 : ℕ)
  have p : 0 ≤ N := by unfold N; omega
  have q : 999 ≤ N := by unfold N; omega
  have high : (2:ℤ)*edge σ i ≤ N := by unfold edge N; rw [Fin.val_rev]; omega
  have a := mul_le_mul_of_nonneg_left (show (i.val:ℤ) ≤ 18 by omega) p
  have b := mul_self_le_mul_self p (show N ≤ 2 * (N - edge σ i) by omega)
  have c := mul_le_mul_of_nonneg_left (show N ≤ 20*m by unfold N m; omega) p
  have d := mul_le_mul_of_nonneg_left q p
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  change cost N i.val + cost N (edge σ i) ≤ 16*N*m
  unfold cost
  linarith only [sq_nonneg (i.val:ℤ),a,b,c,d,p]

theorem cutoff (hn : 1000 ≤ n) :
    ∃ k : ℕ, 20*k ≤ n-1+20 ∧ 19 ≤ (band σ k).card ∧
      (k = 0 ∨ (band σ (k-1)).card ≤ 18) := by
  have enough : 19 ≤ (band σ ((n-1)/20+1)).card := by
    have h : 19 ≤ n := by omega
    have r : (univ : Finset (Fin 19)).card = 19 := by simp
    refine r.ge.trans (card_le_card_of_injOn (Fin.castLE h) ?_ (Fin.castLE_injective h).injOn)
    exact fun i _ => short_row σ hn _ i.isLt
  have ex : ∃ k, 19 ≤ (band σ k).card := ⟨_,enough⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex, ?_⟩
  · have := Nat.find_min' ex enough
    omega
  · by_cases h : Nat.find ex = 0
    · exact .inl h
    · have := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
      exact .inr (by omega)

lemma margins (hn : 1000 ≤ n) {k : ℕ} (h : 20*k ≤ n-1+20)
    {a : Fin n} (ha : a ∈ quadrant σ k) :
    a.val + k ≤ n-1 ∧ (σ a).val + k ≤ n-1 := by
  let N : ℤ := (n-1 : ℕ)
  have p : 0 ≤ N := by unfold N; omega
  have q : 18*(k:ℤ) ≤ N := by unfold N; omega
  have z : 0 ≤ cost N (σ a).val := (mul_nonneg p (Int.natCast_nonneg _)).trans
    (cost_lower (by omega) (by unfold N; omega))
  have fee := anchor_fee σ ha
  constructor
  · by_contra! bad
    have hi : 0 ≤ N - a.val := by unfold N; omega
    have r := mul_self_le_mul_self hi (show N - a.val ≤ (k:ℤ) by unfold N; omega)
    have f := mul_le_mul_of_nonneg_left q p
    have g := mul_le_mul_of_nonneg_left q (show 0 ≤ (k:ℤ) by omega)
    have pos : 0 < (k:ℤ)^2 := mul_self_pos.mpr (by omega) |>.trans_eq (sq _).symm
    unfold cost at z fee
    linarith only [r,f,g,pos,z,fee]
  · have := (mem_filter.mp ha).2
    rw [Fin.val_rev] at this
    omega

lemma large_cutoff (hn : 960000000001 ≤ n)
    (hσ : Fin.revPerm * σ * Fin.revPerm = σ)
    (best : ∀ τ : Equiv.Perm (Fin n), (colors τ).card ≤ (colors σ).card)
    {k : ℕ} (many : 19 ≤ (band σ k).card) : 10000 ≤ k := by
  by_contra! small
  obtain ⟨l,r⟩ := corners σ hn hσ best
  have cover : band σ k ⊆ (univ.filter (fun i : Fin n => i.val + (σ i).val ≤ 190000)) ∪
      (univ.filter (fun i : Fin n => i.val + (σ i).rev.val ≤ 190000)) := by
    intro i hi
    have e := (fee_lower σ i).trans (mem_filter.mp hi).2
    have w : (i.val:ℤ) + edge σ i ≤ 16*(k:ℤ) := by
      apply le_of_mul_le_mul_left _ (show 0 < ((n-1 : ℕ):ℤ) by omega)
      linarith only [e]
    simp only [mem_union,mem_filter,mem_univ,true_and]
    unfold edge at w
    omega
  have := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add l r))
  omega

end RookScale

namespace RookScale

variable {n : ℕ}

def square (n k : ℕ) : Finset (Fin n × Fin n) :=
  let r := univ.filter fun i : Fin n => i.val < k
  r ×ˢ r

lemma inside {k : ℕ} {p : Fin n × Fin n} :
    p ∈ square n k ↔ p.1.val < k ∧ p.2.val < k := by simp [square]

lemma area {k : ℕ} (h : k ≤ n) : (square n k).card = k*k := by
  let R := univ.filter fun i : Fin n => i.val < k
  have im : R.image Fin.val = range k := by
    ext x
    simp only [R,mem_image,mem_filter,mem_univ,true_and,mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact hi
    · exact fun hx => ⟨⟨x,hx.trans_le h⟩,hx,rfl⟩
  have r : R.card = k := (card_image_iff.mpr Fin.val_injective.injOn).symm.trans
    ((congrArg Finset.card im).trans (card_range _))
  change (R ×ˢ R).card = _
  rw [card_product,r]

lemma one_per_row {k : ℕ} (T : Finset (Fin n × Fin n))
    (sub : T ⊆ square n k) (inj : ∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → p.2 = q.2) :
    T.card ≤ k := by
  refine le_trans (card_le_card_of_injOn (t:=range k) (fun p => p.1.val) ?_ ?_)
    (card_range _).le
  · exact fun p hp => mem_range.mpr (inside.mp (sub hp)).1
  · intro p hp q hq he
    exact Prod.ext (Fin.ext he) (inj p hp q hq (Fin.ext he))

variable (σ : Equiv.Perm (Fin n))

def illegal (k : ℕ) (f : Fin n → Fin n) := (square n k).filter fun p => p.2 = f p.1

lemma illegal_size (k : ℕ) (f : Fin n → Fin n) : (illegal k f).card ≤ k := by
  apply one_per_row _ (filter_subset _ _)
  intro p hp q hq e
  exact (mem_filter.mp hp).2.trans ((congrArg f e).trans (mem_filter.mp hq).2.symm)

def equal_hits (k : ℕ) (a b : Fin n) := (square n k).filter fun p => hit σ p a = hit σ p b

lemma equal_hits_size (k : ℕ) (a b : Fin n) (ne : b ≠ a) :
    (equal_hits σ k a b).card ≤ k := by
  apply one_per_row _ (filter_subset _ _)
  intro p hp q hq e
  have r := (mem_filter.mp hp).2
  have s := (mem_filter.mp hq).2
  simp only [hit, norm, Nat.cast_add, e] at r s
  have zero : ((σ b).val - ((σ a).val:ℤ)) * (p.2.val - (q.2.val:ℤ)) = 0 := by
    linarith only [r,s]
  rcases mul_eq_zero.mp zero with h | h
  · exact (ne (σ.injective (Fin.ext (by omega)))).elim
  · exact Fin.ext (by omega)

def collision (k : ℕ) (a : Fin n) :=
  (square n k).filter fun p => hit σ p a ∈ colors σ

lemma collision_size (hn : 960000000001 ≤ n) (hs : ∀ i : Fin n, σ i.rev = (σ i).rev)
    {k : ℕ} (hk : 10000 ≤ k) (top : 20*k ≤ n-1+20)
    (few : (band σ (k-1)).card ≤ 18) {a : Fin n} (ha : a ∈ quadrant σ k) :
    550 * (collision σ k a).card ≤ 378*k*k := by
  let T := collision σ k a
  let F := fun p => hit σ p a
  have bound (p) (hp : p ∈ T) : p.1.val < k ∧ p.2.val < k :=
    inside.mp (mem_filter.mp hp).1
  have map : Set.MapsTo F T (inventory σ k) := by
    intro p hp
    exact covers σ (by omega) hs (by omega) (mem_filter.mp hp).2 (shifted σ ha (bound p hp))
  have count (c : ℤ) : 550 * (T.filter fun p => F p = c).card ≤ k := by
    obtain ⟨x,y⟩ := margins σ (by omega) top ha
    let N : ℤ := (n-1 : ℕ)
    have lower := fee_lower σ a
    have upper := (mem_filter.mp (mem_filter.mp ha).1).2
    have ab : (a.val:ℤ) + edge σ a ≤ 16*(k:ℤ) := by
      apply le_of_mul_le_mul_left _ (show 0 < N by unfold N; omega)
      linarith only [lower,upper]
    unfold edge at ab
    rw [min_eq_left (mem_filter.mp ha).2] at ab
    refine single_circle N (N-a.val) (N-(σ a).val) c k hk
      (by unfold N; omega) (by omega) (by omega) (by omega) (by omega)
      (by unfold N; omega) (by unfold N; omega) _
      (fun p hp => bound p (mem_filter.mp hp).1) ?_
    intro p hp
    have same := (mem_filter.mp hp).2
    change hit σ p a = c at same
    rw [← same]
    unfold radius hit norm N
    rw [Nat.cast_add,Nat.cast_add]
    ring
  have t := sum_le_sum (s:=inventory σ k) (fun c _ => count c)
  rw [← mul_sum, ← card_eq_sum_card_fiberwise map, sum_const_nat (m:=k) (fun _ _ => rfl)] at t
  exact t.trans (Nat.mul_le_mul_right k (inventory_size σ few))

end RookScale

namespace RookScale

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

def trouble (k : ℕ) (A : Finset (Fin n)) (a : Fin n) :=
  illegal k σ ∪ illegal k (fun i => σ i.rev) ∪ collision σ k a ∪
    (A.erase a).biUnion (equal_hits σ k a)

lemma clean (hn : 960000000001 ≤ n) (hs : ∀ i : Fin n, σ i.rev = (σ i).rev)
    {k : ℕ} (hk : 10000 ≤ k) (top : 20*k ≤ n-1+20)
    (few : (band σ (k-1)).card ≤ 18)
    {A : Finset (Fin n)} (sz : A.card = 10) (sub : A ⊆ quadrant σ k) :
    ∃ p ∈ square n k, 4 ≤ (A.filter fun a => p ∉ trouble σ k A a).card := by
  let r := fun a p => p ∉ trouble σ k A a
  have ar := area (by omega : k ≤ n)
  have lo (a) (ha : a ∈ A) :
      3*(k*k)/10 + 1 ≤ ((square n k).bipartiteAbove r a).card := by
    have ties : ((A.erase a).biUnion (equal_hits σ k a)).card ≤ 9*k := by
      refine card_biUnion_le.trans ((sum_le_sum (s:=A.erase a)
        (fun b hb => equal_hits_size σ k a b (mem_erase.mp hb).1)).trans ?_)
      rw [sum_const_nat (m:=k) (fun _ _ => rfl),card_erase_of_mem ha,sz]
    have t : (trouble σ k A a).card ≤ k + k + (collision σ k a).card + 9*k :=
      (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add (illegal_size k σ)
          (illegal_size k (fun i => σ i.rev)))) (le_refl _))) ties)
    have e := collision_size σ hn hs hk top few (sub ha)
    rw [Nat.mul_assoc] at e
    have h' := card_sdiff_add_card_inter (square n k) (trouble σ k A a)
    have b : (square n k ∩ trouble σ k A a).card ≤ (trouble σ k A a).card :=
      card_le_card inter_subset_right
    have mult := Nat.mul_le_mul_right k hk
    suffices 3*(k*k)/10 + 1 ≤ ((square n k) \ trouble σ k A a).card by
      simpa only [bipartiteAbove,r,sdiff_eq_filter] using this
    omega
  by_contra! bad
  have hi (p) (hp : p ∈ square n k) : (A.bipartiteBelow r p).card ≤ 3 :=
    Nat.le_of_lt_succ (bad p hp)
  have bound := card_mul_le_card_mul r lo hi
  rw [sz,ar] at bound
  omega

end RookScale

namespace RookScale

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

lemma place_far (hn : 1000 ≤ n) (hs : ∀ i : Fin n, σ i.rev = (σ i).rev)
    {k : ℕ} (top : 20*k ≤ n-1+20) {p : Fin n × Fin n} (hp : p ∈ square n k)
    (a : Fin n) (ha : a ∈ quadrant σ k) :
    hit σ p a ∈ colors (σ * Equiv.swap p.1 (σ.symm p.2)) := by
  have h := inside.mp hp
  have b := margins σ hn top ha
  have x : p.1.val < a.rev.val := by rw [Fin.val_rev]; omega
  have y : p.2.val < (σ a).rev.val := by rw [Fin.val_rev]; omega
  have ne : a.rev ≠ σ.symm p.2 := by
    intro e
    have hh := congrArg σ e
    rw [hs, σ.apply_symm_apply] at hh
    exact y.ne (congrArg Fin.val hh.symm)
  have lt : p.1 < a.rev := x
  refine mem_image.mpr ⟨(p.1,a.rev), mem_filter.mpr ⟨mem_univ _,lt⟩, ?_⟩
  change ((p.1 : ℤ) - a.rev)^2 +
    ((σ (Equiv.swap p.1 (σ.symm p.2) p.1) : ℤ) -
      σ (Equiv.swap p.1 (σ.symm p.2) a.rev))^2 = hit σ p a
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne lt.ne' ne, σ.apply_symm_apply, hs]
  have e (u v : Fin n) : (u : ℤ) - v.rev = -(((n-1 : ℕ) : ℤ) - ↑(u.val + v.val)) := by
    rw [Fin.val_rev]
    omega
  rw [e, e, neg_sq, neg_sq]
  rfl

theorem sparse_swap (hn : 960000000001 ≤ n) (hs : ∀ i : Fin n, σ i.rev = (σ i).rev)
    {k : ℕ} (hk : 10000 ≤ k) (top : 20*k ≤ n-1+20)
    (few : (band σ (k-1)).card ≤ 18) (anchors : 10 ≤ (quadrant σ k).card) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card := by
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq anchors
  obtain ⟨p,hp,num⟩ := clean σ hn hs hk top few sz sub
  let G := A.filter fun a => p ∉ trouble σ k A a
  have nonempty : G.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) num)
  obtain ⟨a,ha⟩ := nonempty
  have good : p.2 ≠ σ p.1.rev := fun e => (mem_filter.mp ha).2
    (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,e⟩))))
  have inj : Set.InjOn (hit σ p) G := by
    intro b hb c hc t
    by_contra ne
    exact (mem_filter.mp hb).2 (mem_union_right _ (mem_biUnion.mpr
      ⟨c,mem_erase.mpr ⟨Ne.symm ne,(mem_filter.mp hc).1⟩,mem_filter.mpr ⟨hp,t⟩⟩))
  let x := p.1
  let y := σ.symm p.2
  have hy : σ y = p.2 := σ.apply_symm_apply p.2
  have h := inside.mp hp
  have notRev : x.rev ≠ y := fun e => good (by change p.2 = σ x.rev; rw [e,hy])
  refine ⟨x,y,?_,?_,?_⟩
  · intro e
    have bad : p.2 = σ p.1 := by change p.2 = σ x; rw [e,hy]
    exact (mem_filter.mp ha).2 (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_filter.mpr ⟨hp,bad⟩))))
  · intro i hi
    rcases hi with hix | hiy
    · subst i
      refine not_or.mpr ⟨?_, notRev⟩
      intro e
      have z := congrArg Fin.val e
      rw [Fin.val_rev] at z
      unfold x at z
      omega
    · subst i
      refine not_or.mpr ⟨?_, ?_⟩
      · intro e
        apply notRev
        rw [← e, Fin.rev_rev]
      · intro e
        have z := congrArg σ e
        rw [hs,hy] at z
        have e' := congrArg Fin.val z
        rw [Fin.val_rev] at e'
        omega
  · refine le_trans num (card_le_card_of_injOn (hit σ p) ?_ inj)
    intro b hb
    refine mem_sdiff.mpr ⟨place_far σ (by omega) hs top hp b (sub (mem_filter.mp hb).1), ?_⟩
    intro oldc
    exact (mem_filter.mp hb).2 (mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨hp,oldc⟩)))

lemma flip_band (k : ℕ) : band (Fin.revPerm * σ) k = band σ k := by
  have e (i : Fin n) : edge (Fin.revPerm * σ) i = edge σ i := by
    change min (σ i).rev.val (σ i).rev.rev.val = min (σ i).val (σ i).rev.val
    rw [Fin.rev_rev,min_comm]
  ext i
  unfold band
  rw [mem_filter,mem_filter]
  unfold fee
  rw [e]

lemma side {k : ℕ} (many : 19 ≤ (band σ k).card) :
    10 ≤ (quadrant σ k).card ∨ 10 ≤ (quadrant (Fin.revPerm * σ) k).card := by
  have cover : band σ k ⊆ quadrant σ k ∪ quadrant (Fin.revPerm * σ) k := by
    intro i hi
    rcases le_total (σ i).val (σ i).rev.val with l | r
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,l⟩)
    · refine mem_union_right _ (mem_filter.mpr ⟨by rw [flip_band]; exact hi,?_⟩)
      change (σ i).rev.val ≤ (σ i).rev.rev.val
      rwa [Fin.rev_rev]
  have := (card_le_card cover).trans (card_union_le _ _)
  omega

lemma on_side (hn : 960000000001 ≤ n) (hs : ∀ i : Fin n, σ i.rev = (σ i).rev)
    {k : ℕ} (top : 20*k ≤ n-1+20) (few : k = 0 ∨ (band σ (k-1)).card ≤ 18)
    (anchors : 10 ≤ (quadrant σ k).card) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card := by
  by_cases hk : 10000 ≤ k
  · exact sparse_swap σ hn hs hk top (few.resolve_left (by omega)) anchors
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq anchors
  apply gain σ hn hs sz
  intro i hi
  have q := sub hi
  have e := (fee_lower σ i).trans (mem_filter.mp (mem_filter.mp q).1).2
  have w : (i.val:ℤ) + edge σ i ≤ 16*(k:ℤ) := by
    apply le_of_mul_le_mul_left _ (show 0 < ((n-1 : ℕ):ℤ) by omega)
    linarith only [e]
  unfold edge at w
  rw [min_eq_left (mem_filter.mp q).2] at w
  omega

/-- The two rows belong to different two-element orbits of reversal.
Their transposition creates at least four previously absent distances. -/
theorem four_new (hn : 960000000001 ≤ n) (hs : ∀ i : Fin n, σ i.rev = (σ i).rev) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card := by
  obtain ⟨k,top,many,few⟩ := cutoff σ (by omega)
  rcases side σ many with l | r
  · exact on_side σ hn hs top few l
  · obtain ⟨x,y,ne,sep,t⟩ := on_side (Fin.revPerm * σ) hn (fun i => congrArg Fin.rev (hs i))
      top (by rw [flip_band]; exact few) r
    rw [mul_assoc, reflected, reflected] at t
    exact ⟨x,y,ne,sep,t⟩

theorem large_board (hn : 960000000001 ≤ n)
    (best : ∀ τ : Equiv.Perm (Fin n), (colors τ).card ≤ (colors σ).card) :
    Fin.revPerm * σ * Fin.revPerm ≠ σ := by
  intro hσ
  have hs (i : Fin n) : σ i.rev = (σ i).rev := by
    have e := DFunLike.congr_fun hσ i.rev
    change (σ i.rev.rev).rev = σ i.rev at e
    rw [Fin.rev_rev] at e
    exact e.symm
  obtain ⟨x,y,_,sep,g⟩ := four_new σ hn hs
  obtain ⟨τ,t⟩ := upgrade σ hs x y sep g
  exact (best τ).not_gt t

end RookScale

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R3.H2 := by
  intro n hn σ hσ
  apply RookScale.four_new σ hn
  intro i
  have e := DFunLike.congr_fun hσ i.rev
  change (σ i.rev.rev).rev = σ i.rev at e
  rw [Fin.rev_rev] at e
  exact e.symm
