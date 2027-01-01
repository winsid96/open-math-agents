import FormalConjectures.Wikipedia.Irrational
import Mathlib

/-!
# Dyadic Farey certificates for Euler's constant

Source: https://en.wikipedia.org/wiki/Irrational_number#Open_questions
Credit: @winsid96

A finite inverse-factorial correction and an atanh sum give rational
intervals at N = 2^k. The analytic input H1 is one logarithm increment.
The arithmetic input H2 asks for bracketing fractions with determinant
one and a large denominator sum. The implication below is conditional.
-/

namespace OMA.R_Irrational_irrational_eulerMascheroniConstant_R3

open Real Finset Filter Topology

section

/-- The forward difference of one inverse factorial. -/
lemma diff (t : ℝ) (n : ℕ) (hn : 0 < n) (k : ℕ) :
    t / ((k+1:ℝ)*n.ascFactorial (k+1)) - t / ((k+1:ℝ)*(n+1).ascFactorial (k+1)) =
      t / n.ascFactorial (k+2) := by
  have hp (j : ℕ) : (0:ℝ) < n.ascFactorial j := by
    cases n with
    | zero => omega
    | succ n => exact Nat.cast_pos.mpr (Nat.ascFactorial_pos n j)
  have ha := hp (k+1)
  have hb : (0:ℝ) < (n+1).ascFactorial (k+1) :=
    Nat.cast_pos.mpr (Nat.ascFactorial_pos n _)
  apply mul_right_cancel₀ (hp (k+2)).ne'
  rw [sub_mul, div_mul_cancel₀ _ (hp (k+2)).ne']
  have h1 : t / ((k+1:ℝ)*n.ascFactorial (k+1)) * n.ascFactorial (k+2) =
      t * ((n:ℝ) + (k+1)) / (k+1) := by
    rw [Nat.ascFactorial_succ (n:=n) (k:=k+1)]
    push_cast
    field_simp
  have head : n.ascFactorial (k+2) = n*(n+1).ascFactorial (k+1) :=
    (Nat.succ_ascFactorial n (k+1)).symm
  rw [h1, head]
  push_cast
  field_simp
  ring

lemma asc_limit (k : ℕ) :
    Tendsto (fun n : ℕ => (n.ascFactorial (k+1) : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro n
  apply Nat.cast_le.mpr
  rw [show n.ascFactorial (k+1) = n*(n+1).ascFactorial k from
    (Nat.succ_ascFactorial n k).symm]
  exact Nat.le_mul_of_pos_right n (Nat.ascFactorial_pos n k)

/-- Two telescoping inequalities trap a limit from opposite sides. -/
lemma trap (u e : ℕ → ℝ) (x : ℝ) (hu : Tendsto u atTop (𝓝 x))
    (he : Tendsto e atTop (𝓝 0))
    (hs : ∀ i : ℕ, 0 < i → 0 ≤ u i - u (i+1) ∧ u i - u (i+1) ≤ e i - e (i+1))
    (n : ℕ) (hn : 0 < n) : u n - e n ≤ x ∧ x ≤ u n := by
  have h (i : ℕ) (hi : n ≤ i) : u n - e n ≤ u i - e i ∧ u i ≤ u n := by
    induction i, hi using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ i hi ih =>
      obtain ⟨ha,hb⟩ := hs i (hn.trans_le hi)
      constructor <;> linarith [ih.1,ih.2]
  have hl := hu.sub he
  rw [sub_zero] at hl
  exact ⟨ge_of_tendsto hl ((eventually_ge_atTop n).mono fun i hi => (h i hi).1),
    le_of_tendsto hu ((eventually_ge_atTop n).mono fun i hi => (h i hi).2)⟩

/-- The integer distances from the two endpoints are both at least one. -/
lemma farey (a b c d : ℕ) (q : ℚ) (hd : b*c = a*d+1)
    (hl : (a:ℝ) < b*(q:ℝ)) (hr : d*(q:ℝ) < (c:ℝ)) :
    b+d ≤ q.den := by
  have hp : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have he : (q:ℝ)*q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have hl' := mul_lt_mul_of_pos_right hl hp
  have hr' := mul_lt_mul_of_pos_right hr hp
  rw [mul_assoc, he] at hl'
  rw [mul_assoc, he] at hr'
  have h₁ : (a:ℤ)*q.den < b*q.num := by exact_mod_cast hl'
  have h₂ : (d:ℤ)*q.num < c*q.den := by exact_mod_cast hr'
  have h₃ : (b:ℤ)*c = a*d+1 := by exact_mod_cast hd
  have hlb : (1:ℤ) ≤ b*q.num - a*(q.den:ℤ) := by omega
  have hrb : (1:ℤ) ≤ c*(q.den:ℤ) - d*q.num := by omega
  have hk : (b:ℤ)+d ≤ (q.den:ℤ) := by
    nlinarith only [mul_le_mul_of_nonneg_left hlb (Int.natCast_nonneg d),
      mul_le_mul_of_nonneg_left hrb (Int.natCast_nonneg b),
      congrArg (fun v : ℤ => v*q.den) h₃]
  exact_mod_cast hk

end

section

/-- Keep the truncation order fixed when passing to infinity. -/
lemma enclose (C : ℕ → ℚ) (hC : C 0 = 1)
    (hs : ∀ n m : ℕ, 0 < n →
      Real.log (n+1:ℝ) - Real.log n -
        (∑ k ∈ range (m+2), (C k : ℝ) / (n+1).ascFactorial (k+1)) ∈
          Set.Icc 0 (((m+1).factorial:ℝ) / n.ascFactorial (m+2)))
    (N m : ℕ) (hN : 0 < N) :
    let v := (harmonic N : ℝ) - Real.log N -
      ∑ i ∈ range (m+1), (C (i+1) : ℝ) / (((i:ℝ)+1) * (N+1).ascFactorial (i+1))
    v - (m.factorial:ℝ)/N.ascFactorial (m+1) ≤ Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant ≤ v := by
  let T := fun n : ℕ => ∑ i ∈ range (m+1),
    (C (i+1) : ℝ) / (((i:ℝ)+1) * (n+1).ascFactorial (i+1))
  let u := fun n : ℕ => (harmonic n : ℝ) - Real.log n - T n
  let E := fun n : ℕ => (m.factorial:ℝ)/n.ascFactorial (m+1)
  have ht : Tendsto T atTop (𝓝 (∑ _i ∈ range (m+1), (0:ℝ))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have ha := (asc_limit i).comp (tendsto_add_atTop_nat 1)
    have hh := (ha.inv_tendsto_atTop).const_mul ((C (i+1) : ℝ) / (i+1))
    simpa only [mul_zero, Pi.inv_apply, Function.comp_apply, div_mul_eq_mul_div,
      div_eq_mul_inv, mul_inv, mul_assoc] using hh
  rw [sum_const_zero] at ht
  have hu : Tendsto u atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa only [sub_zero] using Real.tendsto_harmonic_sub_log.sub ht
  have he : Tendsto E atTop (𝓝 0) := by
    simpa only [E, mul_zero, Pi.inv_apply, div_eq_mul_inv] using
      (asc_limit m).inv_tendsto_atTop.const_mul (m.factorial:ℝ)
  refine trap u E _ hu he (fun n hn => ?_) N hN
  have hd : T n - T (n+1) =
      ∑ k ∈ range (m+1), (C (k+1):ℝ) / (n+1).ascFactorial (k+2) := by
    unfold T
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => diff _ _ (Nat.succ_pos n) k
  have hb : E n - E (n+1) = ((m+1).factorial:ℝ) / n.ascFactorial (m+2) := by
    have hx (r : ℝ) : ((m+1).factorial : ℝ) / (((m:ℝ)+1)*r) = (m.factorial:ℝ)/r := by
      rw [Nat.factorial_succ]
      push_cast
      rw [mul_div_mul_left _ _ (by positivity)]
    have h := diff ((m+1).factorial:ℝ) n hn m
    rw [hx,hx] at h
    exact h
  have h := hs n m hn
  rw [Set.mem_Icc, sum_range_succ', ← hd, hC] at h
  have h0 : ((1:ℚ):ℝ) / (n+1).ascFactorial 1 = ((n:ℝ)+1)⁻¹ := by
    simp [Nat.ascFactorial_succ]
  rw [h0] at h
  rw [hb]
  simp only [u,harmonic_succ]
  push_cast
  constructor <;> linarith [h.1,h.2]

end

/-- A one-step expansion with a signed error. The Cauchy numbers C(k)
are the integrals of the rising factorials on the unit interval. -/
def H1 : Prop :=
  let C := fun k : ℕ => ∑ j ∈ range (k+1), (Nat.stirlingFirst k j : ℚ) / (j+1:ℚ)
  ∀ n m : ℕ, 0 < n →
    Real.log (n+1:ℝ) - Real.log n -
      (∑ k ∈ range (m+2), (C k : ℝ) / (n+1).ascFactorial (k+1)) ∈
        Set.Icc 0 (((m+1).factorial:ℝ) / n.ascFactorial (m+2))

/-- Find arbitrarily late pairs of Farey neighbors strictly bracketing
a rational interval. This is the unresolved arithmetic input. -/
def H2 : Prop :=
  let C := fun k : ℕ => ∑ j ∈ range (k+1), (Nat.stirlingFirst k j : ℚ) / (j+1:ℚ)
  ∀ M : ℕ, ∃ k : ℕ, M ≤ k ∧
    let n := 2^k
    let L := 2 * ∑ i ∈ range n, (1/3:ℚ)^(2*i+1) / (2*i+1:ℚ)
    let U := harmonic n - k*L -
      ∑ i ∈ range (n+1), C (i+1) / (((i:ℚ)+1) * (n+1).ascFactorial (i+1))
    let E := (n.factorial:ℚ) / n.ascFactorial (n+1) +
      k * (2 * (1/3:ℚ)^(2*n+1) / (1-(1/3:ℚ)^2))
    ∃ a b c d : ℕ, b*c = a*d+1 ∧ 2^(2*n/3) ≤ b+d ∧
      (a:ℚ) < b*(U-E) ∧ d*U < (c:ℚ)

/-- Pass from the harmonic enclosures to the rational interval for the
dyadic sample. Use the positive Taylor series of atanh at 1/3. -/
lemma dyadic (h : H1) (k : ℕ) :
  let C := fun k : ℕ => ∑ j ∈ range (k+1), (Nat.stirlingFirst k j : ℚ) / (j+1:ℚ)
  let n := 2^k
  let L := 2 * ∑ i ∈ range n, (1/3:ℚ)^(2*i+1) / (2*i+1:ℚ)
  let U := harmonic n - k*L -
      ∑ i ∈ range (n+1), C (i+1) / (((i:ℚ)+1) * (n+1).ascFactorial (i+1))
  let E := (n.factorial:ℚ) / n.ascFactorial (n+1) +
    k * (2 * (1/3:ℚ)^(2*n+1) / (1-(1/3:ℚ)^2))
  ((U-E:ℚ) : ℝ) ≤ Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant ≤ (U:ℝ) := by
  intro C n L U E
  have h0 : C 0 = 1 := by simp [C]
  have hn : 0 < n := by dsimp [n]; positivity
  have ht := enclose C h0 h n n hn
  have hlog : Real.log n = (k:ℝ)*Real.log 2 := by
    simp [n,Real.log_pow]
  have hlo := Real.sum_range_le_log_div (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num) n
  have hhi := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num) n
  rw [show (1+1/3:ℝ)/(1-1/3) = 2 by norm_num] at hlo hhi
  dsimp only at ht
  rw [hlog] at ht
  dsimp only [U,L,E]
  push_cast
  rw [mul_div_assoc (2:ℝ) ((1/3:ℝ)^(2*n+1)) (1-(1/3:ℝ)^2)]
  constructor <;> linarith only [ht.1,ht.2,
    mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg k)]

theorem main : H1 → H2 → type_of% @Irrational.irrational_eulerMascheroniConstant := by
  intro h₁ h₂
  rintro ⟨q,hq⟩
  obtain ⟨k,hk,a,b,c,d,hd,hs,hl,hr⟩ := h₂ (2*q.den)
  have h := dyadic h₁ k
  rw [← hq] at h
  have hl' := mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg b)
  have hr' := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg d)
  have hden : b+d ≤ q.den := by
    apply farey a b c d q hd
    · exact lt_of_lt_of_le (by exact_mod_cast hl) hl'
    · exact lt_of_le_of_lt hr' (by exact_mod_cast hr)
  have hpow : k < 2^k := Nat.lt_two_pow_self
  have hbig : 2*2^k/3 < 2^(2*2^k/3) := Nat.lt_two_pow_self
  omega

end OMA.R_Irrational_irrational_eulerMascheroniConstant_R3
