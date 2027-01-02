import OMAReductions.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H2_R1

-- Reduction OeisA38552.largestEven_lt_largestOdd_negFundDisc.R2.H2.R1.H2.R1
-- Credit: @winsid96

/-!
# Two power sums for A038552

Give each negative fundamental discriminant of class number n the weight
|D|^k, where k is twice the binary length of n for n positive. Write A and
B for the odd and even weight totals, C for the sum of squared odd weights.
The cutoffs are on the squarefree radicands, so the even weight uses 4t.

We ask for two estimates at independently chosen arbitrarily large cutoffs.
The first, A^2 ≤ 2n C, bounds the effective number of odd terms after
weighting. The second, 2n B < A when the odd part is present, only uses
the first moments. These are sufficient estimates, stronger than comparing
the two extreme values. Neither estimate is proved here.

For calibration, both inequalities hold on every even row through n = 2000
of the Garcia, Grenié, Lee and Molteni data once the entire row is used.
https://sites.unimi.it/molteni/research/class_numbers/class_numbers.html
This check on the published data is external to the proof.
-/

namespace OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H2_R1_H2_R1

/-- Control the second moment when every point is below the same ceiling. -/
theorem weighted_bound (s : Finset ℕ) (k B : ℕ) (h : ∀ d ∈ s, d ≤ B) :
    (∑ d ∈ s, d^(2*k)) ≤ B^k * ∑ d ∈ s, d^k := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h d hd) k)

/-- One term suffices for a lower bound on a raw moment. -/
theorem even_lower (s : Finset ℕ) (k d : ℕ) (hd : d ∈ s) :
    d^k ≤ ∑ x ∈ s, x^k :=
  Finset.single_le_sum (f := fun x : ℕ => x^k) (fun _ _ => Nat.zero_le _) hd

/-- The exponent and multiplier are arbitrary. The concentration bound is
only used at the second cutoff. There is no need to synchronize cutoffs. -/
theorem overshoot (s S E : Finset ℕ) (k c b : ℕ) (incl : s ⊆ S) (mem : b ∈ E)
    (balance : c * (∑ e ∈ E, e^k) < ∑ d ∈ s, d^k)
    (mass : (∑ d ∈ S, d^k)^2 ≤ c * (∑ d ∈ S, d^(2*k))) :
    ∃ d ∈ S, b < d := by
  by_contra! h
  have hmono : (∑ d ∈ s, d^k) ≤ ∑ d ∈ S, d^k :=
    Finset.sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _)
  have hlt := lt_of_le_of_lt (Nat.mul_le_mul_left c (even_lower E k b mem))
    (balance.trans_le hmono)
  have hpos := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hu := mass.trans (Nat.mul_le_mul_left c (weighted_bound S k b h))
  rw [pow_two, ← mul_assoc] at hu
  exact (Nat.mul_lt_mul_of_pos_right hlt hpos).not_ge hu

open OeisA38552
open OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H2_R1 (test_iff rounding extension_iff)

open Classical in
/-- Odd concentration at arbitrarily large radicand cutoffs. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → ∀ L : ℕ, ∃ X ≥ L,
    let k := 2 * (Nat.log 2 n + 1)
    let S := (Finset.range (X+1)).filter fun d =>
      d % 4 = 3 ∧ Squarefree d ∧ HasClassNumber d n
    (∑ d ∈ S, d^k)^2 ≤ 2*n * (∑ d ∈ S, d^(2*k))

open Classical in
/-- A first moment imbalance at arbitrarily large radicand cutoffs. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → ∀ L : ℕ, ∃ X ≥ L,
    let k := 2 * (Nat.log 2 n + 1)
    let S := (Finset.range (X+1)).filter fun d =>
      d % 4 = 3 ∧ Squarefree d ∧ HasClassNumber d n
    let T := (Finset.range (X+1)).filter fun t =>
      (t % 4 = 1 ∨ t % 4 = 2) ∧ Squarefree t ∧ HasClassNumber t n
    S.Nonempty → 2*n * (∑ t ∈ T, (4*t)^k) < ∑ d ∈ S, d^k

/-- Every even discriminant is beaten by an odd one whenever both occur. -/
theorem above_even (h₁ : H1) (h₂ : H2) (r t n : ℕ)
    (hr : r % 4 = 3) (ht : t % 4 = 1 ∨ t % 4 = 2)
    (sr : Squarefree r) (st : Squarefree t) (hn : Even n)
    (cr : HasClassNumber r n) (ct : HasClassNumber t n) :
    ∃ u, 4*t < u ∧ u % 4 = 3 ∧ Squarefree u ∧ HasClassNumber u n := by
  classical
  let k := 2 * (Nat.log 2 n + 1)
  let S := fun X : ℕ => (Finset.range (X+1)).filter fun d =>
    d % 4 = 3 ∧ Squarefree d ∧ HasClassNumber d n
  obtain ⟨X, hx, hX⟩ := h₂ n hn (max r t)
  let T := (Finset.range (X+1)).filter fun d =>
    (d % 4 = 1 ∨ d % 4 = 2) ∧ Squarefree d ∧ HasClassNumber d n
  obtain ⟨Y, hy, hY⟩ := h₁ n hn X
  have hrX : r ∈ S X :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr, sr, cr⟩
  have htX : t ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht, st, ct⟩
  have incl : S X ⊆ S Y := by
    intro d hd
    obtain ⟨hdx, h⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hdx) (Nat.succ_le_succ hy)), h⟩
  let E := T.image (fun d => 4*d)
  have hb : 4*t ∈ E := Finset.mem_image.mpr ⟨t, htX, rfl⟩
  have hbnd : 2*n * (∑ e ∈ E, e^k) < ∑ d ∈ S X, d^k := by
    unfold E
    rw [Finset.sum_image]
    · exact hX ⟨r, hrX⟩
    · intro a _ b _ hab
      change 4*a = 4*b at hab
      omega
  obtain ⟨u, hu, gt⟩ := overshoot (S X) (S Y) E k (2*n) (4*t) incl hb hbnd hY
  exact ⟨u, gt, (Finset.mem_filter.mp hu).2⟩

theorem main : H1 → H2 → OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H2_R1.H2 := by
  intro h₁ h₂
  apply (test_iff rounding).mpr
  apply extension_iff.mpr
  intro r t n _ gap hr ht sr st hn cr ct
  obtain ⟨u, hu, _, su, cu⟩ := above_even h₁ h₂ r t n hr ht sr st hn cr ct
  exact ⟨u, gap.trans hu, su, cu⟩

end OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2_H2_R1_H2_R1
