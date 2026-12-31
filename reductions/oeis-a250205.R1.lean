import OMAStatements.S_oeis_a250205

/-!
# A single trace test for the base-six Riesel problem

Source: https://oeis.org/A250205
Credit: @winsid96
The Frobenius and trace lemmas are due to @NikitaSergeev07 in A236374.R2.
Coefficient data: http://www.noprimeleftbehind.net/crus/all-ks-riesel-base6.txt
and http://www.noprimeleftbehind.net/crus/Riesel-conjectures.htm#R6 (December 2026).

For N = n * 6^k - 1 in the target range and k ≥ 7, primality is equivalent
to C_{n * 6^(k-1)}(t) = 1 mod N for some integer t. Here C is the monic
Chebyshev polynomial. In any residue characteristic p dividing N, a root
u with trace t has order dividing p-1 or p+1. The prescribed trace makes
u^(n * 6^(k-1)) a primitive sixth root. Thus the order of u^n contains
both 2^k and 3^k, and p ≥ 6^k - 1. The converse uses a primitive root of
order N+1 and descends its trace to the prime field.

For efficient checking, compute C_n(t) modulo N by doubling and then
apply x ↦ (x^3 - 3x)^2 - 2 exactly k-1 times. This avoids constructing
the polynomial or factoring n. For the first six exponents use ordinary
primality checks.

Moving each coefficient to the last multiple by a power of six below the
cutoff leaves 56,457 coefficients from 14,115 through 84,686. H1 has 56,440
short entries and H2 has the sixteen longer ones. Both tables still need
formal verification. H3 is the open chain 1597, 9582, 57492. Its exponent
is for 1597. The sieve uses 7, 43, 37, 19, 11 and 13. The equivalence
lastChain shows that no prime for 1597 is lost in imposing those classes.
-/

namespace OMA.R_oeis_a250205_R1

section

/-- One trace value forces both prime-power components of the order. -/
lemma sixOrder {K : Type*} [Field K] (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0)
    (v : K) (hv : v ≠ 0) (a : ℕ) (ht : v ^ (6^a) + (v ^ (6^a))⁻¹ = 1) :
    6^(a+1) ∣ orderOf v := by
  let z := v ^ (6^a)
  have hz : z ≠ 0 := pow_ne_zero _ hv
  have he : z^2 + 1 = z := by
    have hm := congrArg (fun x : K => z * x) ht
    change z * (z + z⁻¹) = z * 1 at hm
    rwa [mul_add, mul_inv_cancel₀ hz, mul_one, ← pow_two] at hm
  have hc : z^3 = -1 := by linear_combination (z + 1) * he
  have hne : z^2 ≠ 1 := by
    intro h
    apply h3
    have e : z = 2 := by linear_combination h - he
    rw [e] at h
    linear_combination h
  have one : z^6 = 1 := by rw [show 6 = 3 * 2 by decide, pow_mul, hc]; norm_num
  have u : (v ^ (3^(a+1))) ^ (2^a) = z^3 := by
    rw [← pow_mul, ← show v ^ (6^a) = z from rfl, ← pow_mul, pow_succ,
      show (6 : ℕ) = 3 * 2 by decide, mul_pow]
    congr 1
    ring
  have w : (v ^ (2^(a+1))) ^ (3^a) = z^2 := by
    rw [← pow_mul, ← show v ^ (6^a) = z from rfl, ← pow_mul, pow_succ,
      show (6 : ℕ) = 2 * 3 by decide, mul_pow]
    congr 1
    ring
  have two : orderOf (v ^ (3^(a+1))) = 2^(a+1) := by
    apply orderOf_eq_prime_pow
    · rw [u, hc]
      intro bad
      exact h2 (by linear_combination -bad)
    · rw [pow_succ 2 a, pow_mul, u, ← pow_mul]
      exact one
  have three : orderOf (v ^ (2^(a+1))) = 3^(a+1) := by
    apply orderOf_eq_prime_pow
    · rw [w]
      exact hne
    · rw [pow_succ 3 a, pow_mul, w, ← pow_mul]
      exact one
  rw [show (6 : ℕ) = 2 * 3 by decide, mul_pow]
  apply (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd
  · rw [← two]
    exact orderOf_pow_dvd _
  · rw [← three]
    exact orderOf_pow_dvd _

end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/oeis-a236374.R2.lean#L29-L48 (via LTS Wiki)
theorem root_power (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    (u : K) (hu : u ≠ 0) (t : ℤ) (ht : u + u⁻¹ = t) :
    u^(p-1) = 1 ∨ u^(p+1) = 1 := by
  have hp := Fact.out (p := p.Prime)
  have hf : (t : K)^p = t := by
    let f := ZMod.castHom (R := K) (m := p) (by exact dvd_refl p)
    have h := congrArg f (ZMod.pow_card (t : ZMod p))
    simpa only [map_pow, map_intCast] using h
  have he : u^p + (u⁻¹)^p = u + u⁻¹ := by
    rw [← add_pow_char, ht, hf]
  have hi : u^p * (u⁻¹)^p = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu, one_pow]
  have hfactors : (u^p-u)*(u^p-u⁻¹) = 0 := by
    linear_combination (u^p)*he - hi + (mul_inv_cancel₀ hu : u*u⁻¹=1)
  rcases mul_eq_zero.mp hfactors with h | h
  · left
    have hh := sub_eq_zero.mp h
    rw [← Nat.sub_add_cancel hp.pos, pow_succ] at hh
    exact mul_right_cancel₀ hu (by simpa using hh : u^(p-1)*u = 1*u)
  · right
    rw [pow_succ, sub_eq_zero.mp h, inv_mul_cancel₀ hu]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/oeis-a236374.R2.lean#L50-L64 (via LTS Wiki)
theorem trace_roots {K : Type*} [Field K] (t : ℤ) (u : K) (hu : u ≠ 0)
    (ht : u + u⁻¹ = t) (n : ℕ) :
    (((Polynomial.Chebyshev.C ℤ ((n : ℕ) : ℤ)).eval t : ℤ) : K) = u^n + (u⁻¹)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Polynomial.Chebyshev.C_zero]; ring
  | one => simpa using ht.symm
  | more n h0 h1 =>
    push_cast
    rw [Polynomial.Chebyshev.C_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    push_cast
    push_cast at h1
    rw [h0, h1, ← ht]
    simp only [pow_succ]
    have hi := mul_inv_cancel₀ hu
    linear_combination u^n*hi + (u⁻¹)^n*hi

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/oeis-a236374.R2.lean#L66-L78 (via LTS Wiki)
theorem exists_trace_root {K : Type*} [Field K] [IsAlgClosed K] (h2 : (2:K) ≠ 0)
    (t : ℤ) : ∃ u : K, u ≠ 0 ∧ u+u⁻¹=t := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((t:K)^2-4) (by decide : 0 < 2)
  let u := ((t:K)+z)/2
  have he : u^2-(t:K)*u+1 = 0 := by
    dsimp [u]
    field_simp
    linear_combination hz
  have hu : u ≠ 0 := by intro h; simp [h] at he
  refine ⟨u, hu, ?_⟩
  apply mul_right_cancel₀ hu
  rw [add_mul, inv_mul_cancel₀ hu]
  linear_combination he

-- The least-factor argument below adapts NikitaSergeev07's binary trace criterion.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/oeis-a236374.R2.lean#L99-L143 (via LTS Wiki)
/-- A single residue of one suffices for both factors of the base. -/
theorem sixthCertificate (N h a : ℕ) (t : ℤ)
    (hn : 1 < N) (h2 : ¬ 2 ∣ N) (h3 : ¬ 3 ∣ N) (size : N < (6^(a+1)-1)^2)
    (trace : (N : ℤ) ∣ (Polynomial.Chebyshev.C ℤ ((h*6^a : ℕ) : ℤ)).eval t - 1) :
    N.Prime := by
  by_contra hcomposite
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hp4 : 3 < p := by
    have p2 : p ≠ 2 := fun e => h2 (e ▸ hpN)
    have p3 : p ≠ 3 := fun e => h3 (e ▸ hpN)
    have := hp.two_le
    omega
  let K := AlgebraicClosure (ZMod p)
  have htwo : (2 : K) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    simpa using (CharP.cast_eq_zero_iff K p 2).not.mpr h
  have hthree : (3 : K) ≠ 0 := by
    have h : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
    simpa using (CharP.cast_eq_zero_iff K p 3).not.mpr h
  obtain ⟨u, hu, ht⟩ := exists_trace_root htwo t
  have one : (((Polynomial.Chebyshev.C ℤ ((h*6^a : ℕ) : ℤ)).eval t : ℤ) : K) = 1 := by
    have hd := (show (p : ℤ) ∣ (N : ℤ) by exact_mod_cast hpN).trans trace
    have hz := (CharP.intCast_eq_zero_iff K p _).mpr hd
    rw [Int.cast_sub, Int.cast_one, sub_eq_zero] at hz
    exact hz
  have terms := (trace_roots t u hu ht (h*6^a)).symm.trans one
  have div := sixOrder htwo hthree (u^h) (pow_ne_zero _ hu) a (by
    simpa only [← pow_mul, ← inv_pow] using terms)
  have pbound : 6^(a+1) ≤ p+1 := by
    rcases root_power p u hu t ht with h1 | h1
    · have hpw : (u^h)^(p-1) = 1 := by rw [pow_right_comm, h1, one_pow]
      have := Nat.le_of_dvd (by omega : 0 < p-1) (div.trans (orderOf_dvd_of_pow_eq_one hpw))
      omega
    · have hpw : (u^h)^(p+1) = 1 := by rw [pow_right_comm, h1, one_pow]
      exact Nat.le_of_dvd (by omega) (div.trans (orderOf_dvd_of_pow_eq_one hpw))
  have hlow : 6^(a+1)-1 ≤ p := by omega
  have := Nat.pow_le_pow_left hlow 2
  have := Nat.minFac_sq_le_self (by omega : 0 < N) hcomposite
  dsimp [p] at *
  omega

end

section

/-- A small divisor rules out an entire progression of exponents. -/
lemma excludedClass {k : ℕ} (hp : (1597 * 6^k - 1).Prime)
    (p d r : ℕ) (lo : 1 < p) (hi : p < 1596)
    (cycle : 6^d ≡ 1 [MOD p]) (hit : 1597 * 6^r ≡ 1 [MOD p]) : k % d ≠ r := by
  intro h
  have eq : 6 ^ k ≡ 6 ^ r [MOD p] := by
    conv_lhs => rw [← Nat.mod_add_div k d, h, pow_add, pow_mul]
    simpa only [one_pow, mul_one] using (cycle.pow (k/d)).mul_left (6^r)
  have dv := ((eq.mul_left 1597).trans hit).symm.dvd'
  have pos : 0 < (6 : ℕ)^k := by positivity
  rcases hp.eq_one_or_self_of_dvd p dv with bad | bad <;> omega

/-- Only eight residues per 180 exponents remain for the outstanding chain. -/
lemma residualClasses {k : ℕ} (hp : (1597 * 6^k - 1).Prime) :
    k % 180 ∈ ({33, 57, 69, 93, 105, 129, 165, 177} : Finset ℕ) := by
  have h2 := excludedClass hp 7 2 0 (by decide) (by decide) (by decide) (by decide)
  have h3 := excludedClass hp 43 3 2 (by decide) (by decide) (by decide) (by decide)
  have h4 := excludedClass hp 37 4 3 (by decide) (by decide) (by decide) (by decide)
  have h9 := excludedClass hp 19 9 0 (by decide) (by decide) (by decide) (by decide)
  have h10 := excludedClass hp 11 10 1 (by decide) (by decide) (by decide) (by decide)
  have h12 := excludedClass hp 13 12 1 (by decide) (by decide) (by decide) (by decide)
  have first : ∀ i : Fin 12, i.val % 2 ≠ 0 → i.val % 3 ≠ 2 → i.val % 4 ≠ 3 →
      i.val ≠ 1 → i.val = 9 := by decide
  have hk : k % 12 = 9 := by
    apply first ⟨k % 12, Nat.mod_lt _ (by decide)⟩
    · simp only [Nat.mod_mod_of_dvd k (by decide : 2 ∣ 12)]; assumption
    · simp only [Nat.mod_mod_of_dvd k (by decide : 3 ∣ 12)]; assumption
    · simp only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 12)]; assumption
    · exact h12
  have classify : ∀ i : Fin 15, (12*i.val+9) % 9 ≠ 0 → (12*i.val+9) % 10 ≠ 1 →
      12*i.val+9 ∈ ({33, 57, 69, 93, 105, 129, 165, 177} : Finset ℕ) := by decide
  let i : Fin 15 := ⟨k % 180 / 12, by omega⟩
  have eq : 12*i.val+9 = k % 180 := by
    have hd := Nat.mod_add_div (k%180) 12
    rw [Nat.mod_mod_of_dvd k (by decide : 12 ∣ 180), hk] at hd
    exact (Nat.add_comm _ _).trans hd
  have HC := classify i
  rw [eq, Nat.mod_mod_of_dvd k (by decide : 9 ∣ 180),
    Nat.mod_mod_of_dvd k (by decide : 10 ∣ 180)] at HC
  exact HC h9 h10

end

section

/-- Completeness for a prime of the form 6e - 1. A primitive root of order
N+1 has a trace in the prime field and its e-th power is a primitive sixth root. -/
lemma traceExists {N e : ℕ} (prime : N.Prime) (he : N+1 = e*6) :
    ∃ t : ℤ, (N : ℤ) ∣ (Polynomial.Chebyshev.C ℤ (e : ℤ)).eval t - 1 := by
  let _ : Fact N.Prime := ⟨prime⟩
  let K := AlgebraicClosure (ZMod N)
  have nz : NeZero ((↑(N+1 : ℕ)) : K) := by
    constructor
    rw [Nat.cast_add, CharP.cast_eq_zero K N, Nat.cast_one, zero_add]
    exact one_ne_zero
  obtain ⟨u, root⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (N+1)
  have hu := root.ne_zero (by omega)
  have frob : u^N = u⁻¹ := by
    apply mul_right_cancel₀ hu
    rw [← pow_succ, root.pow_eq_one, inv_mul_cancel₀ hu]
  have fixed : (u + u⁻¹)^N = u + u⁻¹ := by
    rw [add_pow_char, inv_pow, frob, inv_inv, add_comm]
  obtain ⟨t, ht⟩ := (mem_bot_iff_intCast N K).mp
    ((Subfield.mem_bot_iff_pow_eq_self K N).mpr fixed)
  let z := u ^ e
  have prim : IsPrimitiveRoot z 6 := IsPrimitiveRoot.pow (by omega : 0 < N+1) root he
  have cube : z ^ 3 = -1 := by
    have sq : (z^3)^2 = 1 := by rw [← pow_mul]; exact prim.pow_eq_one
    exact (sq_eq_one_iff.mp sq).resolve_left (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have ne : z + 1 ≠ 0 := by
    intro eq
    have minus := eq_neg_of_add_eq_zero_left eq
    apply prim.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by decide)
    rw [minus]
    norm_num
  have quad : z^2 - z + 1 = 0 := by
    apply mul_right_cancel₀ ne
    linear_combination cube
  refine ⟨t, (CharP.intCast_eq_zero_iff K N _).mp ?_⟩
  rw [Int.cast_sub, Int.cast_one, sub_eq_zero, trace_roots t u hu ht.symm e, inv_pow]
  change z + z⁻¹ = 1
  have hz : z ≠ 0 := pow_ne_zero _ hu
  apply mul_right_cancel₀ hz
  rw [add_mul, inv_mul_cancel₀ hz, one_mul]
  linear_combination quad

end

section

/-- From exponent 7 on, the smooth part alone exceeds the square root threshold. -/
lemma baseSixIff {n a : ℕ} (hn : 0 < n) (ub : n < 84687) (ha : 6 ≤ a) :
    (n * 6^(a+1) - 1).Prime ↔ ∃ t : ℤ, ((n * 6^(a+1) - 1 : ℕ) : ℤ) ∣
      (Polynomial.Chebyshev.C ℤ ((n * 6^a : ℕ) : ℤ)).eval t - 1 := by
  have hb : 279936 ≤ 6^(a+1) :=
    (show 279936 = 6^7 by decide).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 6) (by omega))
  have big := Nat.mul_le_mul_right (6^(a+1)) (show 1 ≤ n by omega)
  rw [one_mul] at big
  have eq : n * 6^(a+1) - 1 + 1 = n * 6^a * 6 := by
    rw [Nat.sub_add_cancel (by omega), pow_succ, mul_assoc]
  constructor
  · exact fun prime => traceExists prime eq
  rintro ⟨t, ht⟩
  apply sixthCertificate _ n a t (by omega) _ _ _ ht
  · omega
  · omega
  · have prod := Nat.mul_le_mul_right (6^(a+1)) (show n ≤ 84684 + 2 by omega)
    have sub : (6^(a+1) - 1 + 1 : ℕ) = 6^(a+1) := by omega
    generalize 6^(a+1) = x at hb prod sub ⊢
    obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
    rw [Nat.succ_sub_one]
    nlinarith [Nat.sub_le (n * y.succ) 1,
      Nat.mul_le_mul_right y (show 84687 ≤ y by omega)]

lemma transfer {n : ℕ} (pos : 0 < n) (ub : n < 84687) (exc : n % 5 ≠ 1)
    (top : ∀ m : ℕ, 14115 ≤ m → m < 84687 → m % 5 ≠ 1 →
      ∃ k : ℕ, 0 < k ∧ (m * 6^k - 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ (n * 6^k - 1).Prime := by
  induction h : 84687 - n using Nat.strong_induction_on generalizing n with
  | h d ih =>
    by_cases hn : 14115 ≤ n
    · exact top n hn ub exc
    obtain ⟨k, hk, hp⟩ := ih (84687 - n * 6) (by omega) (n := n*6)
      (by omega) (by omega) (by omega) rfl
    exact ⟨k+1, by omega, by rw [pow_succ', ← mul_assoc]; exact hp⟩

end

open OMA.S_oeis_a250205

/-- The short table. Exponents 1 through 6 can be handled by ordinary
primality checks. For larger exponents record a single trace. -/
def H1 : Prop :=
  ∀ n : ℕ, 14115 ≤ n → n < 84687 → n % 5 ≠ 1 → n ≠ 57492 →
    n ∉ ({21799, 29847, 33627, 36772, 37295, 40657, 43994, 48950,
      51017, 57023, 57462, 58757, 59095, 77743, 78959, 79815} : Finset ℕ) →
    (∃ k : ℕ, 0 < k ∧ k ≤ 6 ∧ (n * 6^k - 1).Prime) ∨
    ∃ (a : ℕ) (t : ℤ), 6 ≤ a ∧ a < 28000 ∧
      ((n * 6^(a+1) - 1 : ℕ) : ℤ) ∣
      (Polynomial.Chebyshev.C ℤ ((n * 6^a : ℕ) : ℤ)).eval t - 1

/-- The sixteen long entries from the CRUS table. -/
def H2 : Prop :=
  ∀ n ∈ ({21799, 29847, 33627, 36772, 37295, 40657, 43994, 48950,
      51017, 57023, 57462, 58757, 59095, 77743, 78959, 79815} : Finset ℕ),
    ∃ (a : ℕ) (t : ℤ), 6 ≤ a ∧ a < 1723287 ∧
      ((n * 6^(a+1) - 1 : ℕ) : ℤ) ∣
      (Polynomial.Chebyshev.C ℤ ((n * 6^a : ℕ) : ℤ)).eval t - 1

/-- One remaining coefficient. The eight possible classes are proved above. -/
def H3 : Prop :=
  ∃ (a : ℕ) (t : ℤ), 8 ≤ a ∧ (a+1) % 180 ∈ ({33, 57, 69, 93, 105, 129, 165, 177} : Finset ℕ) ∧
    ((1597 * 6^(a+1) - 1 : ℕ) : ℤ) ∣
      (Polynomial.Chebyshev.C ℤ ((1597 * 6^a : ℕ) : ℤ)).eval t - 1

lemma lastChain : H3 ↔ ∃ k : ℕ, 0 < k ∧ (1597 * 6^k - 1).Prime := by
  constructor
  · rintro ⟨a, t, ha, _, cert⟩
    exact ⟨a+1, by omega, (baseSixIff (by decide : 0 < 1597) (by decide) (by omega : 6 ≤ a)).mpr
      ⟨t, cert⟩⟩
  rintro ⟨k, pos, hp⟩
  have cls := residualClasses hp
  have lb : 9 ≤ k := by
    by_contra! small
    rw [Nat.mod_eq_of_lt (by omega : k < 180)] at cls
    simp only [Finset.mem_insert, Finset.mem_singleton] at cls
    omega
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨t, ht⟩ := (baseSixIff (by decide : 0 < 1597) (by decide) (by omega : 6 ≤ a)).mp hp
  exact ⟨a, t, by omega, cls, ht⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a250205.main := by
  intro short long last n pos ub exc
  have top : ∀ m : ℕ, 14115 ≤ m → m < 84687 → m % 5 ≠ 1 →
      ∃ k : ℕ, 0 < k ∧ (m * 6^k - 1).Prime := by
    intro m lo hi hm
    by_cases special : m = 57492
    · subst m
      obtain ⟨a, t, ha, _, ht⟩ := last
      have hp := (baseSixIff (by decide : 0 < 1597) (by decide) (by omega : 6 ≤ a)).mpr ⟨t, ht⟩
      refine ⟨a-1, by omega, ?_⟩
      rw [show a+1 = 2+(a-1) by omega, pow_add, ← mul_assoc] at hp
      exact hp
    have useCert : ∀ (a : ℕ) (t : ℤ), 6 ≤ a → ((m * 6^(a+1) - 1 : ℕ) : ℤ) ∣
      (Polynomial.Chebyshev.C ℤ ((m * 6^a : ℕ) : ℤ)).eval t - 1 →
        ∃ k : ℕ, 0 < k ∧ (m * 6^k - 1).Prime :=
      fun a t ha h => ⟨a+1, by omega, (baseSixIff (by omega : 0 < m) hi ha).mpr ⟨t, h⟩⟩
    by_cases hard : m ∈ ({21799, 29847, 33627, 36772, 37295, 40657, 43994, 48950,
      51017, 57023, 57462, 58757, 59095, 77743, 78959, 79815} : Finset ℕ)
    · obtain ⟨a, t, ha, _, ht⟩ := long m hard
      exact useCert a t ha ht
    rcases short m lo hi hm special hard with ⟨k, hk, _, hp⟩ | ⟨a, t, ha, _, ht⟩
    · exact ⟨k, hk, hp⟩
    · exact useCert a t ha ht
  have h : {k : ℕ | 0 < k ∧ (n * 6^k - 1).Prime}.Nonempty := transfer pos ub exc top
  exact (Nat.sInf_mem h).1

end OMA.R_oeis_a250205_R1
