import OMAReductions.R_mo_93972_R3

-- Reduction mo-93972.R3.H2.R1 of step mo-93972.R3.H2
-- Credit: @winsid96

/-!
For each row of size d = 8 or 9 use the score (sum of signs)² + 8 − d.
It is nonnegative, and vanishes exactly at the forbidden splits. Expand its
square as the sum over ordered pairs of different cells plus the diagonal d.
This leaves eight constant terms and one term per ordered off-diagonal pair.

In H1 a diagram chooses one of those terms per row. Count the cells in each
block used an odd number of times by the chosen pairs. The weight of the block
depends only on this count. The weights follow by counting four-sets in H2.
Only diagrams of even degree at every block survive, since taking parities
preserves the total degree modulo two.

The diagram sum is exactly the sum of the products of row scores over all
balanced colorings. To test for cancellation, discard zero terms. The minimum cost b is the fewest
blocks with odd-cell count different from four. Divide by (−5)^b. Modulo five
only diagrams of cost b contribute, with weight two per block of count two or
six and one for every other block. Thus H1 only asks for nonvanishing when
this positive weighted count is divisible by five. That case remains open.
-/

namespace OMA.R_mo_93972_R3_H2_R1

open Finset

/-- Nonvanishing in the remaining case after the modulo-five test. -/
def H1 : Prop :=
  let w := fun n : ℕ => if n = 0 ∨ n = 8 then (70 : ℤ)
      else if n = 2 ∨ n = 6 then -10 else if n = 4 then 6 else 0
  ∀ (ℓ r : ℕ) (S : Fin r → Finset (Fin ℓ × Fin 8)) (I : Finset (Fin r)),
    (∀ i ∈ I, 8 ≤ (S i).card ∧ (S i).card ≤ 9) →
    (∀ i ∈ I, ∀ x ∈ S i, ∀ y ∈ S i, x.1 = y.1 → x = y) →
    (∀ v : Fin ℓ × Fin 8, (I.filter (fun i => v ∈ S i)).card ≤ 2) →
    (∃ j : Fin ℓ, 4 < (univ.filter (fun k : Fin 8 =>
      ∃ i ∈ I, (j, k) ∈ S i)).card) →
    let m : Fin 8 ⊕ ((Fin ℓ × Fin 8) × (Fin ℓ × Fin 8)) → (Fin ℓ × Fin 8) → ℕ :=
      Sum.elim (fun _ _ => 0)
      (fun p v => (if v = p.1 then 1 else 0) + (if v = p.2 then 1 else 0))
    let D := Fintype.piFinset (fun i : I => (univ : Finset (Fin 8)).disjSum (S i).offDiag)
    let d := fun (f : I → Fin 8 ⊕ ((Fin ℓ × Fin 8) × (Fin ℓ × Fin 8))) (j : Fin ℓ) =>
      (univ.filter (fun k : Fin 8 => (∑ i : I, m (f i) (j, k)) % 2 = 1)).card
    let E := D.filter fun f => ∀ j, w (d f j) ≠ 0
    let c := fun f => (univ.filter fun j => d f j ≠ 4).card
    (∀ b : ℕ, (∀ f ∈ E, b ≤ c f) →
      (5 : ℤ) ∣ ∑ f ∈ E with c f = b, ∏ j, if d f j = 2 ∨ d f j = 6 then (2 : ℤ) else 1) →
    (∑ f ∈ D, ∏ j, w (d f j)) ≠ 0

/-- The eight-cell calculation. Split four-sets by their intersection size
with the set of odd exponents. -/
def H2 : Prop :=
  let w := fun n : ℕ => if n = 0 ∨ n = 8 then (70 : ℤ)
      else if n = 2 ∨ n = 6 then -10 else if n = 4 then 6 else 0
  ∀ n : Fin 8 → ℕ,
    (∑ a ∈ (univ : Finset (Fin 8)).powersetCard 4,
      ∏ k : Fin 8, (if k ∈ a then (1 : ℤ) else -1) ^ n k) =
    w (univ.filter (fun k => n k % 2 = 1)).card

section

variable {V : Type} [Fintype V] [DecidableEq V]

lemma delta_product (s : V → ℤ) (x : V) :
    (∏ v, s v ^ (if v = x then 1 else 0 : ℕ)) = s x := by
  simp only [pow_ite, pow_one, pow_zero]
  simp

/-- Eight empty choices supply the constant. Every ordered off-diagonal pair
contributes the product of its signs. -/
lemma row_score (T : Finset V) (s : V → ℤ) (hs : ∀ x, s x * s x = 1) :
    let m : Fin 8 ⊕ (V × V) → V → ℕ :=
      Sum.elim (fun _ _ => 0)
      (fun p v => (if v = p.1 then 1 else 0) + (if v = p.2 then 1 else 0))
    (∑ b ∈ (univ : Finset (Fin 8)).disjSum T.offDiag, ∏ v, s v ^ m b v) =
      (∑ x ∈ T, s x) ^ 2 + 8 - (T.card : ℤ) := by
  intro m
  have hempty (a : Fin 8) : (∏ v, s v ^ m (.inl a) v) = 1 := by simp [m]
  have hpair (p : V × V) : (∏ v, s v ^ m (.inr p) v) = s p.1 * s p.2 := by
    simp only [m, Sum.elim_inr, pow_add, prod_mul_distrib, delta_product]
  rw [sum_disjSum]
  simp only [hempty, hpair, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, mul_one]
  have h : (∑ x ∈ T, s x) ^ 2 =
      (T.card : ℤ) + ∑ p ∈ T.offDiag, s p.1 * s p.2 := by
    rw [sq, sum_mul_sum, ← sum_product', ← diag_union_offDiag,
      sum_union (disjoint_diag_offDiag T), sum_diag]
    simp [hs]
  rw [h]
  ring

omit [Fintype V] in
lemma sign_difference (T A : Finset V) :
    (∑ x ∈ T, if x ∈ A then (1 : ℤ) else -1) =
      ((T ∩ A).card : ℤ) - ((T \ A).card : ℤ) := by
  rw [sum_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff]
  simp [sub_eq_add_neg]

lemma score_zero_iff (a b : ℕ) (h : 8 ≤ a + b) (h' : a + b ≤ 9) :
    ((a : ℤ) - (b : ℤ)) ^ 2 + 8 - ((a + b : ℕ) : ℤ) = 0 ↔ 4 ≤ a ∧ 4 ≤ b := by
  constructor
  · intro hz
    by_contra hbad
    have hab : (a : ℤ) - (b : ℤ) ≤ -2 ∨ 2 ≤ (a : ℤ) - (b : ℤ) := by omega
    push_cast at hz
    rcases hab with h1 | h1
    · nlinarith
    · nlinarith
  · rintro ⟨ha, hb⟩
    have hcases : (a = 4 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) := by omega
    rcases hcases with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

end

section

/-- Expand once over row choices and then collect all exponents at a cell.
The remaining sum over independent choices in different blocks factors. -/
lemma exchange_sum {I B K C X : Type} [Fintype I] [Fintype B] [Fintype K]
    [DecidableEq B] [DecidableEq I]
    (D : I → Finset X) (P : Finset C) (m : X → B × K → ℕ)
    (s : C → K → ℤ) :
    (∑ A ∈ Fintype.piFinset (fun _ : B => P),
      ∏ i, ∑ b ∈ D i, ∏ v : B × K, s (A v.1) v.2 ^ m b v) =
    ∑ f ∈ Fintype.piFinset D,
      ∏ j : B, ∑ a ∈ P, ∏ k : K, s a k ^ (∑ i, m (f i) (j, k)) := by
  simp_rw [prod_univ_sum D]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [← sum_prod_piFinset P (fun j a => ∏ k : K, s a k ^ (∑ i, m (f i) (j, k)))]
  refine sum_congr rfl fun A _ => ?_
  rw [prod_comm, Fintype.prod_prod_type]
  exact prod_congr rfl fun j _ => prod_congr rfl fun k _ =>
    prod_pow_eq_pow_sum _ _ _

end

section

/-- The sum over all diagrams is exactly the total product of the row scores
over balanced colorings. No degree or transversality assumptions enter here. -/
lemma diagram_sum {ℓ r : ℕ} (S : Fin r → Finset (Fin ℓ × Fin 8)) (I : Finset (Fin r))
    (w : ℕ → ℤ) (hw : ∀ n : Fin 8 → ℕ,
    (∑ a ∈ (univ : Finset (Fin 8)).powersetCard 4,
      ∏ k : Fin 8, (if k ∈ a then (1 : ℤ) else -1) ^ n k) =
    w (univ.filter (fun k => n k % 2 = 1)).card) :
    let m : Fin 8 ⊕ ((Fin ℓ × Fin 8) × (Fin ℓ × Fin 8)) → (Fin ℓ × Fin 8) → ℕ :=
      Sum.elim (fun _ _ => 0)
      (fun p v => (if v = p.1 then 1 else 0) + (if v = p.2 then 1 else 0))
    (∑ a ∈ Fintype.piFinset (fun _ : Fin ℓ => (univ : Finset (Fin 8)).powersetCard 4),
      ∏ i : I, ((∑ x ∈ S i, if x.2 ∈ a x.1 then (1 : ℤ) else -1) ^ 2 + 8 -
        ((S i).card : ℤ))) =
    ∑ f ∈ Fintype.piFinset (fun i : I =>
        (univ : Finset (Fin 8)).disjSum (S i).offDiag),
      ∏ j : Fin ℓ,
        w (univ.filter (fun k : Fin 8 => (∑ i : I, m (f i) (j, k)) % 2 = 1)).card := by
  intro m
  let P := (univ : Finset (Fin 8)).powersetCard 4
  let D := fun i : I => (univ : Finset (Fin 8)).disjSum (S i).offDiag
  let s := fun (a : Finset (Fin 8)) (k : Fin 8) => if k ∈ a then (1 : ℤ) else -1
  refine Eq.trans ?_ ((exchange_sum D P m s).trans ?_)
  · refine sum_congr rfl fun a _ => prod_congr rfl fun i _ => ?_
    exact (row_score (S i) (fun x => s (a x.1) x.2) (by
      intro x
      unfold s
      split <;> decide)).symm
  · refine sum_congr rfl fun f _ => prod_congr rfl fun j _ => ?_
    exact hw (fun k => ∑ i : I, m (f i) (j, k))

end

section

lemma score_nonneg (a b : ℕ) (h : 8 ≤ a + b) (h' : a + b ≤ 9) :
    0 ≤ ((a : ℤ) - (b : ℤ)) ^ 2 + 8 - ((a + b : ℕ) : ℤ) := by
  by_cases hab : 4 ≤ a ∧ 4 ≤ b
  · exact le_of_eq ((score_zero_iff a b h h').mpr hab).symm
  have ht : (a : ℤ) - (b : ℤ) ≤ -2 ∨ 2 ≤ (a : ℤ) - (b : ℤ) := by omega
  push_cast
  rcases ht with ht | ht <;> nlinarith

variable {ℓ r : ℕ}

/-- Represent blockwise choices as a single set of cells. -/
lemma fiber_card (a : Fin ℓ → Finset (Fin 8)) (j : Fin ℓ) :
    ((univ.filter (fun x : Fin ℓ × Fin 8 => x.2 ∈ a x.1)).filter
      (fun x => x.1 = j)).card = (a j).card := by
  have h : ((univ.filter (fun x : Fin ℓ × Fin 8 => x.2 ∈ a x.1)).filter
      (fun x => x.1 = j)) = ({j} : Finset (Fin ℓ)) ×ˢ a j := by
    ext ⟨i, k⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton]
    by_cases he : i = j <;> simp [he]
  simp [h]

theorem total_iff (S : Fin r → Finset (Fin ℓ × Fin 8)) (I : Finset (Fin r))
    (hs : ∀ i ∈ I, 8 ≤ (S i).card ∧ (S i).card ≤ 9) :
    (∑ a ∈ Fintype.piFinset (fun _ : Fin ℓ => (univ : Finset (Fin 8)).powersetCard 4),
      ∏ i : I, ((∑ x ∈ S i, if x.2 ∈ a x.1 then (1 : ℤ) else -1) ^ 2 + 8 -
        ((S i).card : ℤ))) ≠ 0 ↔
    ∃ A : Finset (Fin ℓ × Fin 8),
      (∀ j, (A.filter (fun x => x.1 = j)).card = 4) ∧
      ∀ i ∈ I, (S i ∩ A).card ≤ 3 ∨ (S i \ A).card ≤ 3 := by
  let U := fun a : Fin ℓ → Finset (Fin 8) =>
    univ.filter (fun x : Fin ℓ × Fin 8 => x.2 ∈ a x.1)
  let F := fun (a : Fin ℓ → Finset (Fin 8)) (i : I) =>
    (∑ x ∈ S i, if x.2 ∈ a x.1 then (1 : ℤ) else -1) ^ 2 + 8 - ((S i).card : ℤ)
  have properties (a : Fin ℓ → Finset (Fin 8)) (i : I) :
      0 ≤ F a i ∧ (F a i ≠ 0 ↔
        (S i ∩ U a).card ≤ 3 ∨ (S i \ U a).card ≤ 3) := by
    have he : (∑ x ∈ S i, if x.2 ∈ a x.1 then (1 : ℤ) else -1) =
        ((S i ∩ U a).card : ℤ) - ((S i \ U a).card : ℤ) := by
      rw [← sign_difference]
      simp [U]
    have ht := hs i i.property
    have hc := card_inter_add_card_sdiff (S i) (U a)
    unfold F
    rw [he, ← hc]
    refine ⟨score_nonneg _ _ (by omega) (by omega), ?_⟩
    rw [ne_eq, score_zero_iff _ _ (by omega) (by omega)]
    omega
  constructor
  · intro h
    obtain ⟨a, ha, hne⟩ := exists_ne_zero_of_sum_ne_zero h
    refine ⟨U a, fun j => (fiber_card a j).trans
      (mem_powersetCard.mp (Fintype.mem_piFinset.mp ha j)).2, ?_⟩
    intro i hi
    exact (properties a ⟨i, hi⟩).2.mp (prod_ne_zero_iff.mp hne ⟨i, hi⟩ (mem_univ _))
  · rintro ⟨A, ha, hgood⟩ he
    let a := fun j : Fin ℓ => univ.filter (fun k : Fin 8 => (j, k) ∈ A)
    have hu : U a = A := by ext x; simp [U, a]
    have ham : a ∈ Fintype.piFinset (fun _ : Fin ℓ =>
        (univ : Finset (Fin 8)).powersetCard 4) := by
      apply Fintype.mem_piFinset.mpr
      intro j
      exact mem_powersetCard.mpr ⟨subset_univ _, (fiber_card a j).symm.trans
        (by change ((U a).filter _).card = 4; rw [hu]; exact ha j)⟩
    have hz := (sum_eq_zero_iff_of_nonneg (fun b _ => prod_nonneg
      (fun i _ => (properties b i).1))).mp he a ham
    apply absurd hz
    apply prod_ne_zero_iff.mpr
    intro i _
    apply (properties a i).2.mpr
    rw [hu]
    exact hgood i i.property

end

section

/-- If a weighted sum vanishes, its terms at the least possible exponent of −5
must already cancel modulo five. -/
lemma first_layer {X : Type} (D : Finset X) (c : X → ℕ) (a v : X → ℤ)
    (ha : ∀ x ∈ D, (a x : ZMod 5) = (v x : ZMod 5))
    (hz : (∑ x ∈ D, (-5 : ℤ) ^ c x * a x) = 0)
    (b : ℕ) (hb : ∀ x ∈ D, b ≤ c x) :
    (5 : ℤ) ∣ ∑ x ∈ D with c x = b, v x := by
  have h : (∑ x ∈ D, (-5 : ℤ) ^ (c x - b) * a x) = 0 := by
    apply (mul_eq_zero.mp (show (-5 : ℤ) ^ b * _ = 0 from ?_)).resolve_left
      (pow_ne_zero b (by decide : (-5 : ℤ) ≠ 0))
    rw [mul_sum, ← hz]
    refine sum_congr rfl fun x hx => ?_
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (hb x hx)]
  have he := congrArg (fun t : ℤ => (t : ZMod 5)) h
  change ((5 : ℕ) : ℤ) ∣ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, sum_filter, Int.cast_sum]
  simp only [Int.cast_sum, Int.cast_zero] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro x hx
  by_cases heq : c x = b
  · simp [heq, ha x hx]
  · have hlt : b < c x := lt_of_le_of_ne (hb x hx) (Ne.symm heq)
    have hn := (Nat.sub_pos_of_lt hlt).ne'
    have h5 : ((-5 : ℤ) : ZMod 5) = 0 := by decide
    rw [if_neg heq, Int.cast_zero, Int.cast_mul, Int.cast_pow, h5, zero_pow hn, zero_mul]

/-- Among nonzero diagrams take those with the most four-cell blocks.
After division by the common power of −5, the other block weights
70 and −10 give 1 and 2 modulo five. -/
lemma layer_test {X : Type} {ℓ : ℕ} (D : Finset X) (d : X → Fin ℓ → ℕ) :
    let w := fun n : ℕ => if n = 0 ∨ n = 8 then (70 : ℤ)
      else if n = 2 ∨ n = 6 then -10 else if n = 4 then 6 else 0
    let E := D.filter fun x => ∀ j, w (d x j) ≠ 0
    let c := fun x => (univ.filter fun j => d x j ≠ 4).card
    (∑ x ∈ D, ∏ j, w (d x j)) = 0 →
    ∀ b : ℕ, (∀ x ∈ E, b ≤ c x) →
      (5 : ℤ) ∣ ∑ x ∈ E with c x = b, ∏ j, if d x j = 2 ∨ d x j = 6 then (2 : ℤ) else 1 := by
  intro w E c hz
  let u := fun n : ℕ => if n = 4 then (6 : ℤ) else
    if n = 0 ∨ n = 8 then -14 else 2
  have hu (n : ℕ) (hn : w n ≠ 0) :
      w n = (if n ≠ 4 then (-5 : ℤ) else 1) * u n ∧
      (u n : ZMod 5) = ((if n = 2 ∨ n = 6 then (2 : ℤ) else 1) : ZMod 5) := by
    unfold w at *
    unfold u
    split_ifs at * <;> first | omega | decide
  refine first_layer E c (fun x => ∏ j, u (d x j)) _ ?_ ?_
  · intro x hx
    rw [Int.cast_prod, Int.cast_prod]
    refine prod_congr rfl fun j _ => ?_
    have ht := (hu _ ((mem_filter.mp hx).2 j)).2
    split_ifs at * <;> simpa using ht
  · have hzero : (∑ x ∈ E, ∏ j, w (d x j)) = 0 := by
      refine Eq.trans (sum_subset (filter_subset _ D) ?_) hz
      intro x hx hxe
      by_contra h
      exact hxe (mem_filter.mpr ⟨hx, fun j => prod_ne_zero_iff.mp h j (mem_univ _)⟩)
    refine Eq.trans (sum_congr rfl ?_) hzero
    intro x hx
    have he : (-5 : ℤ) ^ c x = ∏ j, if d x j ≠ 4 then (-5 : ℤ) else 1 := by
      rw [prod_ite, prod_const, prod_const_one, mul_one]
    rw [he, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => (hu _ ((mem_filter.mp hx).2 j)).1.symm

end

theorem main : H1 → H2 → OMA.R_mo_93972_R3.H2 := by
  intro h1 h2 ℓ r S I hs ht hd hh
  let w := fun n : ℕ => if n = 0 ∨ n = 8 then (70 : ℤ)
      else if n = 2 ∨ n = 6 then -10 else if n = 4 then 6 else 0
  apply (total_iff S I hs).mp
  intro hz
  rw [diagram_sum S I w h2] at hz
  let m : Fin 8 ⊕ ((Fin ℓ × Fin 8) × (Fin ℓ × Fin 8)) → (Fin ℓ × Fin 8) → ℕ :=
    Sum.elim (fun _ _ => 0)
    (fun p v => (if v = p.1 then 1 else 0) + (if v = p.2 then 1 else 0))
  let D := Fintype.piFinset (fun i : I => (univ : Finset (Fin 8)).disjSum (S i).offDiag)
  let d := fun (f : I → Fin 8 ⊕ ((Fin ℓ × Fin 8) × (Fin ℓ × Fin 8))) (j : Fin ℓ) =>
    (univ.filter (fun k : Fin 8 => (∑ i : I, m (f i) (j, k)) % 2 = 1)).card
  exact h1 ℓ r S I hs ht hd hh (layer_test D d hz) hz

end OMA.R_mo_93972_R3_H2_R1
