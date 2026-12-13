import OMAReductions.R_oeis_a347391_R1_H2_R1_H1_R1_H1_R1

-- Reduction oeis-a347391.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step oeis-a347391.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @winsid96

namespace OMA.R_oeis_a347391_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
# Six exclusions by forcing prime chains

Write m = 5² 29⁴ d and P = 732533, with successor Q = 732541.
The parent gives Q σ(d) = 625611 A003961(d) and bounds e = v_P(d).
For each prime p of d the exponent is even. Any prime r of σ(d)
outside {3,7,31} therefore forces the prime just before r into d
at least twice. Lemma budget combines these costs at distinct primes,
using integer inequalities throughout.

* If 13 divides e+1 then 127 and 311 are forced. The latter occurs
  six times or at least sixteen times. The two branches fail by
  9 ∤ σ(d) and by a joint bound on P, 127, 311 and 5417.
* Divisors 37, 73 and 95 of e+1 force 139, 283 and 181 respectively.
  In each case the next generation of forced primes is impossible.
  Thus 12, 36, 64, 72, 90 and 94 drop out of the original list of 29.

For the remaining cases strip P^e as well. The two new coefficients
are coprime. Thus the new core t has its shift and its divisor sum
equal to the two specified multiples of the same integer. No prime
below 41 survives. H1 adds exact finite choices for forced valuations
in ten cases. H2 contains the remaining thirteen exponents.
-/

open OMA.S_oeis_a347391 OMA.R_oeis_a347391_R1
open ArithmeticFunction Finset

-- The elementary facts about the prime shift and the stripped equation
-- are from the parent reduction by @adammcarter, building on @pRizz,
-- @Air-crypto and @thehalvo. Individual sources are retained below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/reductions/oeis-a347391.R1.H2.R1.H1.R1.H1.R1.lean (via LTS Wiki)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L15-L26 (via LTS Wiki)
private theorem geom_succ_le (p e : ℕ) :
    (∑ i ∈ range (e + 1 + 1), p ^ i) ≤ (p + 1) * (∑ i ∈ range (e + 1), p ^ i) := by
  let s := ∑ i ∈ range (e + 1), p ^ i
  have hs : 1 ≤ s := by
    simpa [s] using (single_le_sum (f := fun i : ℕ => p ^ i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.succ_pos e) : 0 ∈ range (e + 1)))
  calc
    (∑ i ∈ range (e + 1 + 1), p ^ i) = p * s + 1 := by
      rw [sum_range_succ', mul_sum]
      simp [pow_succ']
    _ ≤ p * s + s := Nat.add_le_add_left hs _
    _ = (p + 1) * s := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L28-L33 (via LTS Wiki)
private theorem geom_le_shifted_pow (p e : ℕ) :
    (∑ i ∈ range (e + 1), p ^ i) ≤ (p + 1) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    exact (geom_succ_le p e).trans ((Nat.mul_le_mul_left _ ih).trans_eq (pow_succ' _ _).symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L35-L40 (via LTS Wiki)
private theorem sigma_le_shift {m : ℕ} (hm : m ≠ 0) : sigma 1 m ≤ A003961 m := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm, shift_prod]
  refine prod_le_prod' fun p hp => ?_
  simp only [Nat.mul_one]
  exact (geom_le_shifted_pow p _).trans
    (Nat.pow_le_pow_left (lt_nextPrime (Nat.prime_of_mem_primeFactors hp)) _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L75-L79 (via LTS Wiki)
private theorem primeShift_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    A003961 (a*b) = A003961 a * A003961 b := by
  unfold A003961
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L81-L85 (via LTS Wiki)
private theorem primeShift_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    A003961 (p^e) = (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1))^e := by
  unfold A003961
  rw [hp.factorization_pow, Finsupp.prod_single_index]
  exact pow_zero _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L96-L98 (via LTS Wiki)
private theorem next_thirty_one : Nat.nth Nat.Prime (Nat.count Nat.Prime 29 + 1) = 31 := by
  have hc : Nat.count Nat.Prime 29 + 1 = Nat.count Nat.Prime 31 := by decide
  rw [hc, Nat.nth_count (by decide : Nat.Prime 31)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L166-L173 (via LTS Wiki)
private theorem shift_is_odd (m : ℕ) : ¬2 ∣ A003961 m := by
  rw [shift_prod]
  intro h
  obtain ⟨q, hq, hdiv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hnext := lt_nextPrime hqprime
  have htwo := hqprime.two_le
  rcases (Nat.dvd_prime (nextPrime_prime q)).mp (Nat.prime_two.dvd_of_dvd_pow hdiv) with h | h <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L175-L183 (via LTS Wiki)
private theorem sigma_mod_two_prime_pow {p : ℕ} (hp : p.Prime) (ho : p % 2 = 1) (a : ℕ) :
    sigma 1 (p^a) % 2 = (a+1) % 2 := by
  rw [sigma_apply_prime_pow hp]
  simp only [Nat.mul_one]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, ho, one_pow]
    simp [Nat.add_mod]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L185-L191 (via LTS Wiki)
private theorem sigma_power_dvd {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    sigma 1 (p ^ m.factorization p) ∣ sigma 1 m := by
  have hs : sigma 1 m = sigma 1 (p ^ m.factorization p) * sigma 1 (ordCompl[p] m) := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hp hm).pow_left _)]
  rw [hs]
  exact dvd_mul_right _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L193-L197 (via LTS Wiki)
private theorem even_exponent_of_odd_sigma {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (ho : p % 2 = 1) (hs : ¬2 ∣ sigma 1 m) : Even (m.factorization p) := by
  have hc : ¬2 ∣ sigma 1 (p ^ m.factorization p) := fun h => hs (h.trans (sigma_power_dvd hm hp))
  rw [Nat.dvd_iff_mod_eq_zero, sigma_mod_two_prime_pow hp ho] at hc
  exact Nat.even_iff.mpr (by omega)

-- Adapted from open-math-agents pull request 262847 (`thehalvo`).
private theorem split_prime {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    sigma 1 m = sigma 1 (p ^ m.factorization p) * sigma 1 (ordCompl[p] m) ∧
    A003961 m = A003961 (p ^ m.factorization p) * A003961 (ordCompl[p] m) := by
  constructor
  · conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    exact isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hp hm).pow_left _)
  · conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    exact primeShift_mul (pow_ne_zero _ hp.ne_zero) (Nat.ordCompl_pos p hm).ne'

-- Adapted from open-math-agents pull request 262847 (`thehalvo`).
private theorem consecutive {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hgap : ∀ x : ℕ, p < x → x < q → ¬ x.Prime) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q := by
  have hle := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
    (show Nat.count Nat.Prime p + 1 ≤ Nat.count Nat.Prime q from
      Nat.count_strict_mono hp hlt)
  rw [Nat.nth_count hq] at hle
  exact le_antisymm hle (le_of_not_gt (fun e => hgap _ (lt_nextPrime hp) e (nextPrime_prime p)))

private theorem next_seven : Nat.nth Nat.Prime (Nat.count Nat.Prime 5 + 1) = 7 := by
  rw [show Nat.count Nat.Prime 5 + 1 = Nat.count Nat.Prime 7 by decide,
    Nat.nth_count (by decide : Nat.Prime 7)]

private theorem big_prime : Nat.Prime 732541 := by norm_num

private theorem pred_prime : Nat.Prime 732533 := by norm_num

private theorem next_big : Nat.nth Nat.Prime (Nat.count Nat.Prime 732533 + 1) = 732541 := by
  apply consecutive pred_prime big_prime (by norm_num)
  intro x hx hx'
  interval_cases x <;> norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L100-L114 (via LTS Wiki)
private theorem shiftPrime_dvd_iff {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ∣ A003961 m ↔ p ∣ m := by
  let r := Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)
  refine ⟨?_, shift_prime_dvd hm hp⟩
  change r ∣ A003961 m → p ∣ m
  rw [shift_prod]
  intro h
  obtain ⟨q, hq, hd⟩ := ((nextPrime_prime p).prime.dvd_finsetProd_iff _).mp h
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hdiv := (nextPrime_prime p).dvd_of_dvd_pow hd
  have he := (Nat.prime_dvd_prime_iff_eq (nextPrime_prime p) (nextPrime_prime q)).mp hdiv
  have hec := Nat.nth_injective Nat.infinite_setOfPred_prime he
  have hqcount : Nat.count Nat.Prime p = Nat.count Nat.Prime q := by omega
  have heq := (Nat.nth_count hp).symm.trans (hqcount ▸ Nat.nth_count hqprime)
  exact heq ▸ Nat.dvd_of_mem_primeFactors hq

/-- Removing 5^2 and 29^4 (template of pull request 262847). -/
private theorem residual {m : ℕ} (ho : Odd m) (h5 : m.factorization 5 = 2)
    (h29 : m.factorization 29 = 4) (h : 7 * sigma 1 m = 3 * A003961 m) :
    ∃ d : ℕ, Odd d ∧ 732541 * sigma 1 d = 625611 * A003961 d ∧
      5^2 * 29^4 * d = m := by
  have hm : m ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have p5 := Nat.prime_five
  have p29 : Nat.Prime 29 := by decide
  let t := ordCompl[5] m
  let d := ordCompl[29] t
  have ht : t ≠ 0 := (Nat.ordCompl_pos 5 hm).ne'
  have he : t.factorization 29 = 4 := by
    unfold t
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne (by decide : (29 : ℕ) ≠ 5), h29]
  have hod : Odd d := (ho.of_dvd_nat (Nat.ordCompl_dvd m 5)).of_dvd_nat (Nat.ordCompl_dvd t 29)
  refine ⟨d, hod, ?_, ?_⟩
  · obtain ⟨hs₅, ht₅⟩ := split_prime hm p5
    obtain ⟨hs₂₉, ht₂₉⟩ := split_prime ht p29
    rw [hs₅, ht₅, hs₂₉, ht₂₉] at h
    change 7 * (sigma 1 (5 ^ m.factorization 5) *
      (sigma 1 (29 ^ t.factorization 29) * sigma 1 d)) =
      3 * (A003961 (5 ^ m.factorization 5) * (A003961 (29 ^ t.factorization 29) * A003961 d)) at h
    rw [h5, he, primeShift_prime_pow p5, primeShift_prime_pow p29, next_seven,
      next_thirty_one, sigma_apply_prime_pow p5, sigma_apply_prime_pow p29] at h
    norm_num [sum_range_succ] at h
    omega
  · have h₁ : 5 ^ m.factorization 5 * t = m := Nat.ordProj_mul_ordCompl_eq_self m 5
    have h₂ : 29 ^ t.factorization 29 * d = t := Nat.ordProj_mul_ordCompl_eq_self t 29
    rw [mul_assoc, ← he, h₂, ← h5, h₁]

private theorem odd_sigma {d : ℕ} (h : 732541 * sigma 1 d = 625611 * A003961 d) :
    ¬ 2 ∣ sigma 1 d := by
  intro h2
  have hh : 2 ∣ 625611 * A003961 d := by
    rw [← h]
    exact dvd_mul_of_dvd_right h2 _
  exact shift_is_odd d ((Nat.prime_two.dvd_mul.mp hh).resolve_left (by decide))

private theorem even_ge_two {e : ℕ} (hp : 0 < e) (he : Even e) : 2 ≤ e := by
  rw [Nat.even_iff] at he
  omega

private theorem same_val {d : ℕ} (hd : d ≠ 0) :
    (5 ^ 2 * 29 ^ 4 * d).factorization 732533 = d.factorization 732533 := by
  have h0 : (5 ^ 2 * 29 ^ 4 : ℕ).factorization 732533 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  rw [Nat.factorization_mul (show (5 ^ 2 * 29 ^ 4 : ℕ) ≠ 0 by norm_num) hd,
    Finsupp.add_apply, h0, zero_add]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/reductions/oeis-a347391.R1.H2.R1.H1.R1.lean#L621-L664 (via LTS Wiki)
private theorem ratio_decreases {p r b a : ℕ} (hp : p.Prime) (hr : p + 1 ≤ r) (hba : b ≤ a) :
    r^b * sigma 1 (p^a) ≤ r^a * sigma 1 (p^b) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hba
  clear hba
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep : sigma 1 (p^(b+i+1)) ≤ r * sigma 1 (p^(b+i)) := by
      simp only [sigma_apply_prime_pow hp, Nat.mul_one]
      exact (geom_succ_le p (b+i)).trans (Nat.mul_le_mul_right _ hr)
    calc
      r^b * sigma 1 (p^(b+(i+1))) ≤ r^b * (r * sigma 1 (p^(b+i))) := Nat.mul_le_mul_left _ hstep
      _ = r * (r^b * sigma 1 (p^(b+i))) := by ring
      _ ≤ r * (r^(b+i) * sigma 1 (p^b)) := Nat.mul_le_mul_left _ ih
      _ = r^(b+(i+1)) * sigma 1 (p^b) := by rw [← Nat.add_assoc, pow_succ']; ring

private theorem trim_ratio {m p r b C M : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hnext : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = r)
    (hb : b ≤ m.factorization p) (h : C * A003961 m ≤ M * sigma 1 m) :
    (C*r^b) * A003961 (ordCompl[p] m) ≤ (M*sigma 1 (p^b)) * sigma 1 (ordCompl[p] m) := by
  let a := m.factorization p
  let z := ordCompl[p] m
  obtain ⟨hs, ht⟩ := split_prime hm hp
  rw [ht, hs, primeShift_prime_pow hp, hnext, ← mul_assoc, ← mul_assoc] at h
  change (C*r^a) * A003961 z ≤ (M*sigma 1 (p^a)) * sigma 1 z at h
  have hgt : p < r := hnext ▸ lt_nextPrime hp
  have hr := ratio_decreases hp (by omega : p+1 ≤ r) hb
  apply Nat.le_of_mul_le_mul_right (c := r^a) _ (pow_pos (by omega) _)
  calc
    (C*r^b) * A003961 z * r^a = r^b * ((C*r^a) * A003961 z) := by ring
    _ ≤ r^b * ((M*sigma 1 (p^a)) * sigma 1 z) := Nat.mul_le_mul_left _ h
    _ = M * (r^b * sigma 1 (p^a)) * sigma 1 z := by ring
    _ ≤ M * (r^a * sigma 1 (p^b)) * sigma 1 z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)
    _ = (M*sigma 1 (p^b)) * sigma 1 z * r^a := by ring

private theorem ratio_coeff_le {m C M : ℕ} (hm : m ≠ 0)
    (h : C*A003961 m ≤ M*sigma 1 m) : C ≤ M :=
  Nat.le_of_mul_le_mul_right (h.trans (Nat.mul_le_mul_left _ (sigma_le_shift hm))) (shift_pos m)

private theorem core_factorization {m p q : ℕ} (hq : q ≠ p) :
    (ordCompl[p] m).factorization q = m.factorization q := by
  rw [Nat.factorization_ordCompl, Finsupp.erase_ne hq]

/-- Combine any finite collection of lower bounds on valuations. Each
triple is a prime, its successor and a lower bound. All arithmetic in
the conclusion is on explicit powers, with no division or rounding. -/
theorem budget {d C M : ℕ} (hd : d ≠ 0) (h : C*A003961 d ≤ M*sigma 1 d)
    (L : List (ℕ × ℕ × ℕ)) (nd : (L.map Prod.fst).Nodup)
    (cert : ∀ t ∈ L, t.1.Prime ∧
      Nat.nth Nat.Prime (Nat.count Nat.Prime t.1 + 1) = t.2.1 ∧ t.2.2 ≤ d.factorization t.1) :
    C * (L.map (fun t => t.2.1 ^ t.2.2 * (t.1-1))).prod ≤
      M * (L.map (fun t => t.1 ^ (t.2.2+1) - 1)).prod := by
  induction L generalizing d C M with
  | nil => simpa using ratio_coeff_le hd h
  | cons t L ih =>
    obtain ⟨p,q,b⟩ := t
    obtain ⟨hp,hq,hb⟩ := cert (p,q,b) (List.mem_cons_self ..)
    change p.Prime at hp
    change Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q at hq
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have hc := trim_ratio hd hp hq hb h
    have step := ih (Nat.ordCompl_pos p hd).ne' hc tail (by
      intro t ht
      obtain ⟨pr,nx,lb⟩ := cert t (List.mem_cons_of_mem _ ht)
      have ne : t.1 ≠ p := fun e => fresh (List.mem_map.mpr ⟨t,ht,e⟩)
      exact ⟨pr,nx,by rw [core_factorization ne]; exact lb⟩)
    have geom : sigma 1 (p^b) * (p-1) = p^(b+1) - 1 := by
      rw [sigma_apply_prime_pow hp]
      simp only [Nat.mul_one]
      exact geom_sum_mul_of_one_le hp.one_lt.le _
    simp only [List.map_cons,List.prod_cons]
    rw [← geom]
    convert Nat.mul_le_mul_right (p-1) step using 1 <;> ring

variable {d : ℕ}

/-- A violation of the product budget rules out a whole collection of
lower bounds simultaneously, regardless of the rest of the support. -/
theorem excluded (L : List (ℕ × ℕ × ℕ)) (nd : (L.map Prod.fst).Nodup)
    (gaps : ∀ t ∈ L, t.1.Prime ∧ t.2.1.Prime ∧
      Nat.nth Nat.Prime (Nat.count Nat.Prime t.1 + 1) = t.2.1)
    (loss : 732541 * (L.map (fun t => t.1 ^ (t.2.2+1) - 1)).prod <
      625611 * (L.map (fun t => t.2.1 ^ t.2.2 * (t.1-1))).prod)
    (bounds : ∀ t ∈ L, t.2.2 ≤ d.factorization t.1)
    (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d) : False := by
  have h0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hd
  apply (not_le.mpr loss)
  refine budget h0 eq.symm.le L nd ?_
  intro t ht
  obtain ⟨hp,_,succ⟩ := gaps t ht
  exact ⟨hp,succ,bounds t ht⟩

/-- A prime divisor of a geometric sum forces the predecessor of that
prime into the core with positive even exponent. -/
theorem propagate {p k s r : ℕ} (hp : p.Prime)
    (pair : s.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime (Nat.count Nat.Prime s + 1) = r)
    (away : ¬r ∣ 625611) (order : r * (p-1) ∣ p^k-1)
    (hk : k ∣ d.factorization p + 1)
    (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d) :
    2 ≤ d.factorization s := by
  have h0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hd
  obtain ⟨hs,hr,succ⟩ := pair
  have hv : r ∣ sigma 1 d := by
    refine dvd_trans ?_ (sigma_power_dvd h0 hp)
    rw [sigma_apply_prime_pow hp]
    simp only [Nat.mul_one]
    apply Nat.dvd_of_mul_dvd_mul_right (show 0 < p-1 from Nat.sub_pos_of_lt hp.one_lt)
    rw [geom_sum_mul_of_one_le hp.one_lt.le]
    exact order.trans (Nat.pow_sub_one_dvd_pow_sub_one p hk)
  have hrA : r ∣ 625611 * A003961 d := eq ▸ dvd_mul_of_dvd_right hv 732541
  have hns := (hr.dvd_mul.mp hrA).resolve_left away
  rw [← succ] at hns
  have hsd := (shiftPrime_dvd_iff h0 hs).mp hns
  exact even_ge_two (hs.factorization_pos_of_dvd h0 hsd)
    (even_exponent_of_odd_sigma h0 hs (Nat.odd_iff.mp (hd.of_dvd_nat hsd)) (odd_sigma eq))

/-- Check whether forcing the predecessor already costs too much. -/
theorem blocked {p k s r : ℕ} (hp : p.Prime)
    (pair : s.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime (Nat.count Nat.Prime s + 1) = r)
    (away : ¬r ∣ 625611) (order : r * (p-1) ∣ p^k-1)
    (loss : 732541 * (s^3-1) < 625611 * (r^2 * (s-1)))
    (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d) :
    ¬k ∣ d.factorization p + 1 := by
  intro hk
  have b := propagate hp pair away order hk hd eq
  refine excluded [(s,r,2)] (by simp) ?_ ?_ ?_ hd eq
  · intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact pair
  · simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using loss
  · intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact b

lemma even_at {p : ℕ} (hp : p.Prime) (po : p % 2 = 1)
    (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d) :
    d.factorization p % 2 = 0 := by
  have h0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hd
  exact Nat.even_iff.mp (even_exponent_of_odd_sigma h0 hp po (odd_sigma eq))

/-- The core is odd, hence the prime shift contributes no factor of 3.
Two different squares with prime bases congruent to 1 modulo 3 cannot
both be exact prime power divisors. -/
theorem at_most_one_three {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (ne : r ≠ p) (cp : 3 ∣ p^2+p+1) (cr : 3 ∣ r^2+r+1)
    (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d)
    (ep : d.factorization p = 2) (er : d.factorization r = 2) : False := by
  have h0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hd
  have sd : 3*3 ∣ sigma 1 d := by
    rw [(split_prime h0 hp).1]
    apply Nat.mul_dvd_mul
    · rw [ep,sigma_apply_prime_pow hp]
      simpa [sum_range_succ,add_assoc,add_comm,add_left_comm] using cp
    · apply dvd_trans _ (sigma_power_dvd (Nat.ordCompl_pos p h0).ne' hr)
      rw [core_factorization ne,er,sigma_apply_prime_pow hr]
      simpa [sum_range_succ,add_assoc,add_comm,add_left_comm] using cr
  have mul : 3*3 ∣ 625611 * A003961 d := eq ▸ dvd_mul_of_dvd_right sd 732541
  rw [show 625611=3*208537 by decide,mul_assoc] at mul
  have sh := (Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) mul)).resolve_left
    (by decide)
  have nx : Nat.nth Nat.Prime (Nat.count Nat.Prime 2 + 1) = 3 := by
    rw [show Nat.count Nat.Prime 2 + 1 = Nat.count Nat.Prime 3 by decide, Nat.nth_count Nat.prime_three]
  rw [← nx] at sh
  exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr ((shiftPrime_dvd_iff h0 Nat.prime_two).mp sh))

theorem start_check : ∀ t ∈ ([] : List (ℕ × ℕ × ℕ)), t.1.Prime ∧
    t.2.1.Prime ∧ Nat.nth Nat.Prime (Nat.count Nat.Prime t.1 + 1) = t.2.1 := by simp

theorem add_check {p q : ℕ} (b : ℕ) {L : List (ℕ × ℕ × ℕ)}
    (pair : p.Prime ∧ q.Prime ∧ Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q)
    (more : ∀ t ∈ L, t.1.Prime ∧ t.2.1.Prime ∧
      Nat.nth Nat.Prime (Nat.count Nat.Prime t.1 + 1) = t.2.1) :
    ∀ t ∈ (p,q,b) :: L, t.1.Prime ∧ t.2.1.Prime ∧
      Nat.nth Nat.Prime (Nat.count Nat.Prime t.1 + 1) = t.2.1 := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · exact pair
  · exact more t h

theorem start_lb (m : ℕ) : ∀ t ∈ ([] : List (ℕ × ℕ × ℕ)), t.2.2 ≤ m.factorization t.1 := by simp

theorem add_lb {p b : ℕ} (q : ℕ) {L : List (ℕ × ℕ × ℕ)} (low : b ≤ d.factorization p)
    (more : ∀ t ∈ L, t.2.2 ≤ d.factorization t.1) :
    ∀ t ∈ (p,q,b) :: L, t.2.2 ≤ d.factorization t.1 := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · exact low
  · exact more t h
lemma pair3 : Nat.Prime 3 ∧ Nat.Prime 5 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 3 + 1) = 5 := by
  have hp : Nat.Prime 3 := by norm_num
  have hr : Nat.Prime 5 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x
  norm_num

lemma pair7 : Nat.Prime 7 ∧ Nat.Prime 11 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 7 + 1) = 11 := by
  have hp : Nat.Prime 7 := by norm_num
  have hr : Nat.Prime 11 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair11 : Nat.Prime 11 ∧ Nat.Prime 13 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 11 + 1) = 13 := by
  have hp : Nat.Prime 11 := by norm_num
  have hr : Nat.Prime 13 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x
  norm_num

lemma pair17 : Nat.Prime 17 ∧ Nat.Prime 19 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 17 + 1) = 19 := by
  have hp : Nat.Prime 17 := by norm_num
  have hr : Nat.Prime 19 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x
  norm_num

lemma pair19 : Nat.Prime 19 ∧ Nat.Prime 23 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 19 + 1) = 23 := by
  have hp : Nat.Prime 19 := by norm_num
  have hr : Nat.Prime 23 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair23 : Nat.Prime 23 ∧ Nat.Prime 29 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 23 + 1) = 29 := by
  have hp : Nat.Prime 23 := by norm_num
  have hr : Nat.Prime 29 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair31 : Nat.Prime 31 ∧ Nat.Prime 37 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 31 + 1) = 37 := by
  have hp : Nat.Prime 31 := by norm_num
  have hr : Nat.Prime 37 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair37 : Nat.Prime 37 ∧ Nat.Prime 41 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 37 + 1) = 41 := by
  have hp : Nat.Prime 37 := by norm_num
  have hr : Nat.Prime 41 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair47 : Nat.Prime 47 ∧ Nat.Prime 53 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 47 + 1) = 53 := by
  have hp : Nat.Prime 47 := by norm_num
  have hr : Nat.Prime 53 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair67 : Nat.Prime 67 ∧ Nat.Prime 71 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 67 + 1) = 71 := by
  have hp : Nat.Prime 67 := by norm_num
  have hr : Nat.Prime 71 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair71 : Nat.Prime 71 ∧ Nat.Prime 73 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 71 + 1) = 73 := by
  have hp : Nat.Prime 71 := by norm_num
  have hr : Nat.Prime 73 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x
  norm_num

lemma pair73 : Nat.Prime 73 ∧ Nat.Prime 79 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 73 + 1) = 79 := by
  have hp : Nat.Prime 73 := by norm_num
  have hr : Nat.Prime 79 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair97 : Nat.Prime 97 ∧ Nat.Prime 101 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 97 + 1) = 101 := by
  have hp : Nat.Prime 97 := by norm_num
  have hr : Nat.Prime 101 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair101 : Nat.Prime 101 ∧ Nat.Prime 103 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 101 + 1) = 103 := by
  have hp : Nat.Prime 101 := by norm_num
  have hr : Nat.Prime 103 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x
  norm_num

lemma pair103 : Nat.Prime 103 ∧ Nat.Prime 107 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 103 + 1) = 107 := by
  have hp : Nat.Prime 103 := by norm_num
  have hr : Nat.Prime 107 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair127 : Nat.Prime 127 ∧ Nat.Prime 131 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 127 + 1) = 131 := by
  have hp : Nat.Prime 127 := by norm_num
  have hr : Nat.Prime 131 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair139 : Nat.Prime 139 ∧ Nat.Prime 149 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 139 + 1) = 149 := by
  have hp : Nat.Prime 139 := by norm_num
  have hr : Nat.Prime 149 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair167 : Nat.Prime 167 ∧ Nat.Prime 173 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 167 + 1) = 173 := by
  have hp : Nat.Prime 167 := by norm_num
  have hr : Nat.Prime 173 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair173 : Nat.Prime 173 ∧ Nat.Prime 179 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 173 + 1) = 179 := by
  have hp : Nat.Prime 173 := by norm_num
  have hr : Nat.Prime 179 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair181 : Nat.Prime 181 ∧ Nat.Prime 191 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 181 + 1) = 191 := by
  have hp : Nat.Prime 181 := by norm_num
  have hr : Nat.Prime 191 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair193 : Nat.Prime 193 ∧ Nat.Prime 197 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 193 + 1) = 197 := by
  have hp : Nat.Prime 193 := by norm_num
  have hr : Nat.Prime 197 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair283 : Nat.Prime 283 ∧ Nat.Prime 293 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 283 + 1) = 293 := by
  have hp : Nat.Prime 283 := by norm_num
  have hr : Nat.Prime 293 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair311 : Nat.Prime 311 ∧ Nat.Prime 313 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 311 + 1) = 313 := by
  have hp : Nat.Prime 311 := by norm_num
  have hr : Nat.Prime 313 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x
  norm_num

lemma pair359 : Nat.Prime 359 ∧ Nat.Prime 367 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 359 + 1) = 367 := by
  have hp : Nat.Prime 359 := by norm_num
  have hr : Nat.Prime 367 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair419 : Nat.Prime 419 ∧ Nat.Prime 421 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 419 + 1) = 421 := by
  have hp : Nat.Prime 419 := by norm_num
  have hr : Nat.Prime 421 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x
  norm_num

lemma pair5417 : Nat.Prime 5417 ∧ Nat.Prime 5419 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 5417 + 1) = 5419 := by
  have hp : Nat.Prime 5417 := by norm_num
  have hr : Nat.Prime 5419 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x
  norm_num

lemma pair1949 : Nat.Prime 1949 ∧ Nat.Prime 1951 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 1949 + 1) = 1951 := by
  have hp : Nat.Prime 1949 := by norm_num
  have hr : Nat.Prime 1951 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x
  norm_num

lemma pair732533 : Nat.Prime 732533 ∧ Nat.Prime 732541 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 732533 + 1) = 732541 := ⟨pred_prime,big_prime,next_big⟩

lemma pair5 : Nat.Prime 5 ∧ Nat.Prime 7 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 5 + 1) = 7 := by
  have hp : Nat.Prime 5 := by norm_num
  have hr : Nat.Prime 7 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x
  norm_num

lemma pair13 : Nat.Prime 13 ∧ Nat.Prime 17 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 13 + 1) = 17 := by
  have hp : Nat.Prime 13 := by norm_num
  have hr : Nat.Prime 17 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair839 : Nat.Prime 839 ∧ Nat.Prime 853 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 839 + 1) = 853 := by
  have hp : Nat.Prime 839 := by norm_num
  have hr : Nat.Prime 853 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair1873 : Nat.Prime 1873 ∧ Nat.Prime 1877 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 1873 + 1) = 1877 := by
  have hp : Nat.Prime 1873 := by norm_num
  have hr : Nat.Prime 1877 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

lemma pair61 : Nat.Prime 61 ∧ Nat.Prime 67 ∧
    Nat.nth Nat.Prime (Nat.count Nat.Prime 61 + 1) = 67 := by
  have hp : Nat.Prime 61 := by norm_num
  have hr : Nat.Prime 67 := by norm_num
  refine ⟨hp,hr,consecutive hp hr (by decide) ?_⟩
  intro x left right
  interval_cases x <;> norm_num

/-- These primes are too small compared to their successor, already at
the least possible positive exponent. -/
lemma too_costly {p q : ℕ}
    (pair : p.Prime ∧ q.Prime ∧ Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q)
    (loss : 732541 * (p^3-1) < 625611 * (q^2*(p-1)))
    (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d) : ¬p ∣ d := by
  intro hpd
  have h0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hd
  have lb := even_ge_two (pair.1.factorization_pos_of_dvd h0 hpd)
    (even_exponent_of_odd_sigma h0 pair.1 (Nat.odd_iff.mp (hd.of_dvd_nat hpd)) (odd_sigma eq))
  refine excluded [(p,q,2)] (by simp) (add_check 2 pair start_check) ?_
    (add_lb q lb (start_lb d)) hd eq
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using loss

theorem rough (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d)
    (h29 : d.factorization 29 = 0) (p : ℕ) (hp : p.Prime) (pd : p ∣ d) : 41 ≤ p := by
  by_contra! lo
  have h0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hd
  have possible : ∀ n : Fin 41, n.val.Prime →
      n.val=2 ∨ n.val=29 ∨ n.val=3 ∨ n.val=5 ∨ n.val=7 ∨ n.val=11 ∨ n.val=13 ∨ n.val=17 ∨ n.val=19 ∨ n.val=23 ∨ n.val=31 ∨ n.val=37 := by decide +kernel
  have small := possible ⟨p,lo⟩ hp
  change p=2 ∨ p=29 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=31 ∨ p=37 at small
  rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.not_even_iff_odd.mpr hd (even_iff_two_dvd.mpr pd)
  · exact (hp.factorization_pos_of_dvd h0 pd).ne' h29
  · exact too_costly pair3 (by decide +kernel) hd eq pd
  · exact too_costly pair5 (by decide +kernel) hd eq pd
  · exact too_costly pair7 (by decide +kernel) hd eq pd
  · exact too_costly pair11 (by decide +kernel) hd eq pd
  · exact too_costly pair13 (by decide +kernel) hd eq pd
  · exact too_costly pair17 (by decide +kernel) hd eq pd
  · exact too_costly pair19 (by decide +kernel) hd eq pd
  · exact too_costly pair23 (by decide +kernel) hd eq pd
  · exact too_costly pair31 (by decide +kernel) hd eq pd
  · exact too_costly pair37 (by decide +kernel) hd eq pd

/-- 67² would contribute 7², though the equation only allows one 7.
Every higher even power of 67 already exceeds the budget. -/
lemma no67 (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d)
    (a : 2 ≤ d.factorization 67) : False := by
  have ae := even_at pair67.1 (by decide) hd eq
  have small : ¬4 ≤ d.factorization 67 := by
    intro a4
    exact excluded [(67,71,4)]
      (by decide +kernel) (add_check 4 pair67 start_check)
      (by decide +kernel) (add_lb 71 a4 (start_lb d)) hd eq
  have two : d.factorization 67 = 2 := by clear hd eq; omega
  have h0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hd
  have sv : 7*7 ∣ sigma 1 d := by
    apply dvd_trans _ (sigma_power_dvd h0 pair67.1)
    rw [two,sigma_apply_prime_pow pair67.1]
    norm_num [sum_range_succ]
  have mul : 7*7 ∣ 625611 * A003961 d := eq ▸ dvd_mul_of_dvd_right sv 732541
  rw [show 625611=7*89373 by decide,mul_assoc] at mul
  have sh := (pair5.2.1.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<7) mul)).resolve_left
    (by decide)
  rw [← next_seven] at sh
  exact too_costly pair5 (by decide +kernel) hd eq ((shiftPrime_dvd_iff h0 Nat.prime_five).mp sh)

/-- A divisor 13 forces 127 and 311. The small valuations of 311
force 193. The large ones leave almost no room for the forced 5417.
In the last case the factor from 732533 itself is essential. -/
theorem ban13 (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d) :
    ¬ 13 ∣ d.factorization 732533 + 1 := by
  intro hk
  have he : 12 ≤ d.factorization 732533 := by clear eq hd; omega
  have a := propagate (k:=13) pred_prime pair127 (by decide +kernel)
    (by decide +kernel) hk hd eq
  have b := propagate (k:=13) pred_prime pair311 (by decide +kernel)
    (by decide +kernel) hk hd eq
  have ae := even_at pair127.1 (by decide) hd eq
  have be := even_at pair311.1 (by decide) hd eq
  have b3 := blocked (k:=3) pair311.1 pair17 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have b5 := blocked (k:=5) pair311.1 pair7 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have b11 := blocked (k:=11) pair311.1 pair19 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have b13 := blocked (k:=13) pair311.1 pair47 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have cases : d.factorization 311 = 6 ∨ 16 ≤ d.factorization 311 := by
    by_cases h : 16 ≤ d.factorization 311
    · exact Or.inr h
    have aux : ∀ n : Fin 16, 2 ≤ n.val → n.val % 2 = 0 →
        ¬3 ∣ n.val+1 → ¬5 ∣ n.val+1 → ¬11 ∣ n.val+1 → ¬13 ∣ n.val+1 → n.val = 6 := by
      decide +kernel
    exact Or.inl (aux ⟨_,Nat.lt_of_not_ge h⟩ b be b3 b5 b11 b13)
  rcases cases with six | large
  · have b6 : 6 ≤ d.factorization 311 := six.ge
    have c := propagate (k:=7) pair311.1 pair193 (by decide +kernel)
      (by decide +kernel) (by rw [six]) hd eq
    have ce := even_at pair193.1 (by decide) hd eq
    have smallA : ¬4 ≤ d.factorization 127 := by
      intro a4
      exact excluded [(127,131,4),(311,313,6),(193,197,2)]
        (by decide +kernel) (add_check 4 pair127 (add_check 6 pair311 (add_check 2 pair193 start_check)))
        (by decide +kernel) (add_lb 131 a4 (add_lb 313 b6 (add_lb 197 c (start_lb d)))) hd eq
    have smallC : ¬4 ≤ d.factorization 193 := by
      intro c4
      exact excluded [(127,131,2),(311,313,6),(193,197,4)]
        (by decide +kernel) (add_check 2 pair127 (add_check 6 pair311 (add_check 4 pair193 start_check)))
        (by decide +kernel) (add_lb 131 a (add_lb 313 b6 (add_lb 197 c4 (start_lb d)))) hd eq
    exact at_most_one_three pair127.1 pair193.1 (by decide) (by decide) (by decide)
      hd eq (by clear eq hd; omega) (by clear eq hd; omega)
  · have smallA : ¬4 ≤ d.factorization 127 := by
      intro a4
      exact excluded [(127,131,4),(311,313,16)]
        (by decide +kernel) (add_check 4 pair127 (add_check 16 pair311 start_check))
        (by decide +kernel) (add_lb 131 a4 (add_lb 313 large (start_lb d))) hd eq
    have u := propagate (k:=3) pair127.1 pair5417 (by decide +kernel)
      (by decide +kernel) (by clear eq hd; omega) hd eq
    have ue := even_at pair5417.1 (by decide) hd eq
    have u3 := blocked (k:=3) pair5417.1 pair11 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hd eq
    have u5 := blocked (k:=5) pair5417.1 pair7 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hd eq
    have u7 := blocked (k:=7) pair5417.1 pair23 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hd eq
    have u11 := blocked (k:=11) pair5417.1 pair19 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hd eq
    have u12 : 12 ≤ d.factorization 5417 := by
      by_contra h
      have aux : ∀ n : Fin 12, 2 ≤ n.val → n.val % 2 = 0 →
          ¬3 ∣ n.val+1 → ¬5 ∣ n.val+1 → ¬7 ∣ n.val+1 → ¬11 ∣ n.val+1 → False := by
        decide +kernel
      exact aux ⟨_,Nat.lt_of_not_ge h⟩ u ue u3 u5 u7 u11
    exact excluded [(732533,732541,12),(127,131,2),(311,313,16),(5417,5419,12)]
      (by decide +kernel) (add_check 12 pair732533 (add_check 2 pair127 (add_check 16 pair311 (add_check 12 pair5417 start_check))))
      (by decide +kernel) (add_lb 732541 he (add_lb 131 a (add_lb 313 large (add_lb 5419 u12 (start_lb d))))) hd eq

theorem no139 (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d)
    (a : 2 ≤ d.factorization 139) : False := by
  have ae := even_at pair139.1 (by decide) hd eq
  have a3 := blocked (k:=3) pair139.1 pair11 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have a4 : 4 ≤ d.factorization 139 := by clear eq hd; omega
  exact excluded [(139,149,4)]
    (by decide +kernel) (add_check 4 pair139 start_check)
    (by decide +kernel) (add_lb 149 a4 (start_lb d)) hd eq

/-- A factor 37 forces 139, which would have to occur exactly twice.
But σ(139²) is divisible by 13, forcing the impossible base 11. -/
theorem ban37 (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d) :
    ¬ 37 ∣ d.factorization 732533 + 1 := by
  intro hk
  have a := propagate (k:=37) pred_prime pair139 (by decide +kernel)
    (by decide +kernel) hk hd eq
  exact no139 hd eq a

theorem no181 (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d)
    (a : 2 ≤ d.factorization 181) : False := by
  have ae := even_at pair181.1 (by decide) hd eq
  have small : ¬4 ≤ d.factorization 181 := by
    intro a4
    exact excluded [(181,191,4)]
      (by decide +kernel) (add_check 4 pair181 start_check)
      (by decide +kernel) (add_lb 191 a4 (start_lb d)) hd eq
  have c := propagate (k:=3) pair181.1 pair73 (by decide +kernel)
    (by decide +kernel) (by clear eq hd; omega) hd eq
  exact excluded [(181,191,2),(73,79,2)]
    (by decide +kernel) (add_check 2 pair181 (add_check 2 pair73 start_check))
    (by decide +kernel) (add_lb 191 a (add_lb 79 c (start_lb d))) hd eq

/-- A factor 95 forces 181, then 73. Their squares together lose
more than the total loss allowed. -/
theorem ban95 (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d) :
    ¬ 95 ∣ d.factorization 732533 + 1 := by
  intro hk
  have a := propagate (k:=95) pred_prime pair181 (by decide +kernel)
    (by decide +kernel) hk hd eq
  exact no181 hd eq a

theorem no283 (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d)
    (a : 2 ≤ d.factorization 283) : False := by
  have ae := even_at pair283.1 (by decide) hd eq
  have a5 := blocked (k:=5) pair283.1 pair37 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have small : ¬6 ≤ d.factorization 283 := by
    intro a6
    exact excluded [(283,293,6)]
      (by decide +kernel) (add_check 6 pair283 start_check)
      (by decide +kernel) (add_lb 293 a6 (start_lb d)) hd eq
  have exact2 : d.factorization 283 = 2 := by
    have no : d.factorization 283 ≠ 4 := fun h => a5 (by rw [h])
    clear eq hd
    omega
  have c := propagate (k:=3) pair283.1 pair71 (by decide +kernel)
    (by decide +kernel) (by rw [exact2]) hd eq
  have f := propagate (k:=3) pair283.1 pair359 (by decide +kernel)
    (by decide +kernel) (by rw [exact2]) hd eq
  have fe := even_at pair359.1 (by decide) hd eq
  have f3 := blocked (k:=3) pair359.1 pair31 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have f4 : 4 ≤ d.factorization 359 := by clear eq hd; omega
  exact excluded [(283,293,2),(71,73,2),(359,367,4)]
    (by decide +kernel) (add_check 2 pair283 (add_check 2 pair71 (add_check 4 pair359 start_check)))
    (by decide +kernel) (add_lb 293 a (add_lb 73 c (add_lb 367 f4 (start_lb d)))) hd eq

/-- A factor 73 forces 283, whose exact exponent 2 forces both
71 and 359. These two additional factors are needed together. -/
theorem ban73 (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d) :
    ¬ 73 ∣ d.factorization 732533 + 1 := by
  intro hk
  have a := propagate (k:=73) pred_prime pair283 (by decide +kernel)
    (by decide +kernel) hk hd eq
  exact no283 hd eq a
/-- A factor 5 in e+1 forces 1949. Applying the earlier exclusions
again to the new exponent gives its short list of possible values. -/
theorem force1949 (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d)
    (hk : 5 ∣ d.factorization 732533 + 1) :
    d.factorization 1949 ∈ [10,12,16,18,22,28,30,36,40,42,46,52,58,60,66,70,78,82,88,96,100,102,106,108,112,120,126,130,136,138,142,148,150] := by
  have b := propagate (k:=5) pred_prime pair1949 (by decide +kernel)
    (by decide +kernel) hk hd eq
  have ev := even_at pair1949.1 (by decide) hd eq
  have ub : d.factorization 1949 < 156 := by
    by_contra! a
    exact excluded [(1949,1951,156)]
      (by decide +kernel) (add_check 156 pair1949 start_check)
      (by decide +kernel) (add_lb 1951 a (start_lb d)) hd eq
  have h3 := blocked (k:=3) pair1949.1 pair17 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have h7 : ¬7 ∣ d.factorization 1949 + 1 := fun h =>
    no67 hd eq (propagate (k:=7) pair1949.1 pair67 (by decide +kernel)
      (by decide +kernel) h hd eq)
  have h5 : ¬5 ∣ d.factorization 1949 + 1 := fun h =>
    no181 hd eq (propagate (k:=5) pair1949.1 pair181 (by decide +kernel)
      (by decide +kernel) h hd eq)
  have h73 : ¬73 ∣ d.factorization 1949 + 1 := fun h =>
    no283 hd eq (propagate (k:=73) pair1949.1 pair283 (by decide +kernel)
      (by decide +kernel) h hd eq)
  have test : ∀ n : Fin 156, 2 ≤ n.val → n.val % 2 = 0 →
      ¬3 ∣ n.val+1 → ¬7 ∣ n.val+1 → ¬5 ∣ n.val+1 → ¬73 ∣ n.val+1 →
      n.val ∈ [10,12,16,18,22,28,30,36,40,42,46,52,58,60,66,70,78,82,88,96,100,102,106,108,112,120,126,130,136,138,142,148,150] := by
    decide +kernel
  exact test ⟨_,ub⟩ b ev h3 h7 h5 h73

theorem force97 (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d)
    (hk : 25 ∣ d.factorization 732533 + 1) :
    d.factorization 97 = 2 := by
  have b := propagate (k:=25) pred_prime pair97 (by decide +kernel)
    (by decide +kernel) hk hd eq
  have ev := even_at pair97.1 (by decide) hd eq
  have ub : d.factorization 97 < 6 := by
    by_contra! a
    exact excluded [(97,101,6)]
      (by decide +kernel) (add_check 6 pair97 start_check)
      (by decide +kernel) (add_lb 101 a (start_lb d)) hd eq
  have h5 := blocked (k:=5) pair97.1 pair7 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have test : ∀ n : Fin 6, 2 ≤ n.val → n.val % 2 = 0 →
      ¬5 ∣ n.val+1 → n.val = 2 := by
    decide +kernel
  exact test ⟨_,ub⟩ b ev h5

theorem force419 (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d)
    (hk : 35 ∣ d.factorization 732533 + 1) :
    d.factorization 419 ∈ [4,6,12,16,22,24,28,30] := by
  have b := propagate (k:=35) pred_prime pair419 (by decide +kernel)
    (by decide +kernel) hk hd eq
  have ev := even_at pair419.1 (by decide) hd eq
  have ub : d.factorization 419 < 34 := by
    by_contra! a
    exact excluded [(419,421,34)]
      (by decide +kernel) (add_check 34 pair419 start_check)
      (by decide +kernel) (add_lb 421 a (start_lb d)) hd eq
  have h11 := blocked (k:=11) pair419.1 pair7 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have h3 := blocked (k:=3) pair419.1 pair11 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have h19 := blocked (k:=19) pair419.1 pair17 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have test : ∀ n : Fin 34, 2 ≤ n.val → n.val % 2 = 0 →
      ¬11 ∣ n.val+1 → ¬3 ∣ n.val+1 → ¬19 ∣ n.val+1 →
      n.val ∈ [4,6,12,16,22,24,28,30] := by
    decide +kernel
  exact test ⟨_,ub⟩ b ev h11 h3 h19

theorem force101 (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d)
    (hk : 17 ∣ d.factorization 732533 + 1) :
    d.factorization 101 = 2 := by
  have b := propagate (k:=17) pred_prime pair101 (by decide +kernel)
    (by decide +kernel) hk hd eq
  have ev := even_at pair101.1 (by decide) hd eq
  have ub : d.factorization 101 < 10 := by
    by_contra! a
    exact excluded [(101,103,10)]
      (by decide +kernel) (add_check 10 pair101 start_check)
      (by decide +kernel) (add_lb 103 a (start_lb d)) hd eq
  have h5 := blocked (k:=5) pair101.1 pair3 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have h9 := blocked (k:=9) pair101.1 pair17 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have h7 : ¬7 ∣ d.factorization 101 + 1 := fun h =>
    no67 hd eq (propagate (k:=7) pair101.1 pair67 (by decide +kernel)
      (by decide +kernel) h hd eq)
  have test : ∀ n : Fin 10, 2 ≤ n.val → n.val % 2 = 0 →
      ¬5 ∣ n.val+1 → ¬9 ∣ n.val+1 → ¬7 ∣ n.val+1 →
      n.val = 2 := by
    decide +kernel
  exact test ⟨_,ub⟩ b ev h5 h9 h7

theorem force167 (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d)
    (hk : 43 ∣ d.factorization 732533 + 1) :
    d.factorization 167 = 2 := by
  have b := propagate (k:=43) pred_prime pair167 (by decide +kernel)
    (by decide +kernel) hk hd eq
  have ev := even_at pair167.1 (by decide) hd eq
  have ub : d.factorization 167 < 6 := by
    by_contra! a
    exact excluded [(167,173,6)]
      (by decide +kernel) (add_check 6 pair167 start_check)
      (by decide +kernel) (add_lb 173 a (start_lb d)) hd eq
  have h5 : ¬5 ∣ d.factorization 167 + 1 := fun h =>
    no67 hd eq (propagate (k:=5) pair167.1 pair67 (by decide +kernel)
      (by decide +kernel) h hd eq)
  have test : ∀ n : Fin 6, 2 ≤ n.val → n.val % 2 = 0 →
      ¬5 ∣ n.val+1 → n.val = 2 := by
    decide +kernel
  exact test ⟨_,ub⟩ b ev h5

theorem force103 (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d)
    (hk : 53 ∣ d.factorization 732533 + 1) :
    d.factorization 103 = 2 := by
  have b := propagate (k:=53) pred_prime pair103 (by decide +kernel)
    (by decide +kernel) hk hd eq
  have ev := even_at pair103.1 (by decide) hd eq
  have ub : d.factorization 103 < 6 := by
    by_contra! a
    exact excluded [(103,107,6)]
      (by decide +kernel) (add_check 6 pair103 start_check)
      (by decide +kernel) (add_lb 107 a (start_lb d)) hd eq
  have h5 := blocked (k:=5) pair103.1 pair7 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have test : ∀ n : Fin 6, 2 ≤ n.val → n.val % 2 = 0 →
      ¬5 ∣ n.val+1 → n.val = 2 := by
    decide +kernel
  exact test ⟨_,ub⟩ b ev h5

theorem force1873 (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d)
    (hk : 67 ∣ d.factorization 732533 + 1) :
    d.factorization 1873 ∈ [6,16,22,28,30,40,42,46,48,52,58,60,66,70] := by
  have b := propagate (k:=67) pred_prime pair1873 (by decide +kernel)
    (by decide +kernel) hk hd eq
  have ev := even_at pair1873.1 (by decide) hd eq
  have ub : d.factorization 1873 < 76 := by
    by_contra! a
    exact excluded [(1873,1877,76)]
      (by decide +kernel) (add_check 76 pair1873 start_check)
      (by decide +kernel) (add_lb 1877 a (start_lb d)) hd eq
  have h5 := blocked (k:=5) pair1873.1 pair7 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have h13 := blocked (k:=13) pair1873.1 pair11 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have h3 := blocked (k:=3) pair1873.1 pair17 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have h11 := blocked (k:=11) pair1873.1 pair61 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have h37 : ¬37 ∣ d.factorization 1873 + 1 := fun h =>
    no139 hd eq (propagate (k:=37) pair1873.1 pair139 (by decide +kernel)
      (by decide +kernel) h hd eq)
  have h19 : ¬19 ∣ d.factorization 1873 + 1 := fun h =>
    no181 hd eq (propagate (k:=19) pair1873.1 pair181 (by decide +kernel)
      (by decide +kernel) h hd eq)
  have h73 : ¬73 ∣ d.factorization 1873 + 1 := fun h =>
    no283 hd eq (propagate (k:=73) pair1873.1 pair283 (by decide +kernel)
      (by decide +kernel) h hd eq)
  have test : ∀ n : Fin 76, 2 ≤ n.val → n.val % 2 = 0 →
      ¬5 ∣ n.val+1 → ¬13 ∣ n.val+1 → ¬3 ∣ n.val+1 → ¬11 ∣ n.val+1 → ¬37 ∣ n.val+1 → ¬19 ∣ n.val+1 → ¬73 ∣ n.val+1 →
      n.val ∈ [6,16,22,28,30,40,42,46,48,52,58,60,66,70] := by
    decide +kernel
  exact test ⟨_,ub⟩ b ev h5 h13 h3 h11 h37 h19 h73

theorem force839 (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d)
    (hk : 71 ∣ d.factorization 732533 + 1) :
    d.factorization 839 ∈ [2,6,8] := by
  have b := propagate (k:=71) pred_prime pair839 (by decide +kernel)
    (by decide +kernel) hk hd eq
  have ev := even_at pair839.1 (by decide) hd eq
  have ub : d.factorization 839 < 10 := by
    by_contra! a
    exact excluded [(839,853,10)]
      (by decide +kernel) (add_check 10 pair839 start_check)
      (by decide +kernel) (add_lb 853 a (start_lb d)) hd eq
  have h5 := blocked (k:=5) pair839.1 pair7 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hd eq
  have test : ∀ n : Fin 10, 2 ≤ n.val → n.val % 2 = 0 →
      ¬5 ∣ n.val+1 → n.val ∈ [2,6,8] := by
    decide +kernel
  exact test ⟨_,ub⟩ b ev h5

theorem force173 (hd : Odd d) (eq : 732541 * sigma 1 d = 625611 * A003961 d)
    (hk : 89 ∣ d.factorization 732533 + 1) :
    d.factorization 173 ∈ [2,4] := by
  have b := propagate (k:=89) pred_prime pair173 (by decide +kernel)
    (by decide +kernel) hk hd eq
  have ev := even_at pair173.1 (by decide) hd eq
  have ub : d.factorization 173 < 6 := by
    by_contra! a
    exact excluded [(173,179,6)]
      (by decide +kernel) (add_check 6 pair173 start_check)
      (by decide +kernel) (add_lb 179 a (start_lb d)) hd eq
  have test : ∀ n : Fin 6, 2 ≤ n.val → n.val % 2 = 0 →
      n.val ∈ [2,4] := by
    decide +kernel
  exact test ⟨_,ub⟩ b ev

/-- A direct enumeration after the divisibility arguments. -/
theorem narrow {e : ℕ} (ev : Even e) (lo : 4 ≤ e) (hi : e ≤ 100)
    (a : ¬3 ∣ e+1) (b : ¬11 ∣ e+1) (c : ¬29 ∣ e+1)
    (f : ¬13 ∣ e+1) (g : ¬37 ∣ e+1) (i : ¬73 ∣ e+1) (j : ¬95 ∣ e+1) :
    e ∈ [4,16,24,34,42,52,66,70,84,88] ∨ e ∈ [6,18,22,30,40,46,48,58,60,78,82,96,100] := by
  have check : (List.range 101).all (fun n => decide
      (n%2=0 → 4 ≤ n → ¬3 ∣ n+1 → ¬11 ∣ n+1 → ¬29 ∣ n+1 →
        ¬13 ∣ n+1 → ¬37 ∣ n+1 → ¬73 ∣ n+1 → ¬95 ∣ n+1 →
        n ∈ [4,16,24,34,42,52,66,70,84,88] ∨ n ∈ [6,18,22,30,40,46,48,58,60,78,82,96,100])) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check e (List.mem_range.mpr (by omega)))
    (Nat.even_iff.mp ev) lo a b c f g i j

/-- No cancellation is possible on removing 732533^e. -/
theorem primitive {e : ℕ}
    (he : e ∈ [4,16,24,34,42,52,66,70,84,88] ∨ e ∈ [6,18,22,30,40,46,48,58,60,78,82,96,100]) :
    Nat.Coprime ((732533^(e+1)-1)/732532) (625611 * 732541^(e-1)) := by
  have check : ([4,16,24,34,42,52,66,70,84,88] ++ [6,18,22,30,40,46,48,58,60,78,82,96,100] : List ℕ).all
      (fun k => decide (Nat.gcd ((732533^(k+1)-1)/732532) (625611 * 732541^(k-1)) = 1)) =
      true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check e (List.mem_append.mpr he))

theorem remove_last {d e : ℕ} (hd : d ≠ 0)
    (h : 732541 * sigma 1 d = 625611 * A003961 d)
    (val : d.factorization 732533 = e) (pos : 0 < e)
    (he : e ∈ [4,16,24,34,42,52,66,70,84,88] ∨ e ∈ [6,18,22,30,40,46,48,58,60,78,82,96,100]) :
    ∃ v : ℕ, A003961 (ordCompl[732533] d) = ((732533^(e+1)-1)/732532) * v ∧
      sigma 1 (ordCompl[732533] d) = (625611 * 732541^(e-1)) * v := by
  let t := ordCompl[732533] d
  let u := (732533^(e+1)-1)/732532
  let z := 625611 * 732541^(e-1)
  have sv : sigma 1 (732533^e) = u := by
    have hmul : sigma 1 (732533^e) * 732532 = 732533^(e+1)-1 := by
      rw [sigma_apply_prime_pow pred_prime]
      simp only [Nat.mul_one]
      exact geom_sum_mul_of_one_le pred_prime.one_lt.le _
    unfold u
    rw [← hmul,Nat.mul_div_cancel _ (by decide : 0 < 732532)]
  have upos : 0 < u := by
    rw [← sv,sigma_apply_prime_pow pred_prime]
    refine lt_of_lt_of_le (by decide : 0 < 1) ?_
    simpa using single_le_sum (f := fun i : ℕ => (732533 : ℕ)^i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.succ_pos e) : 0 ∈ range (e+1))
  obtain ⟨hs,ht⟩ := split_prime hd pred_prime
  change sigma 1 d = sigma 1 (732533^d.factorization 732533) * sigma 1 t at hs
  change A003961 d = A003961 (732533^d.factorization 732533) * A003961 t at ht
  rw [val,sv] at hs
  rw [val,primeShift_prime_pow pred_prime,next_big] at ht
  have heq : u * sigma 1 t = z * A003961 t := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 732541)
    rw [← hs,h,ht,show 732541^e = 732541 * 732541^(e-1) by
      rw [← pow_succ',Nat.sub_add_cancel pos]]
    unfold z
    ring
  have div : u ∣ A003961 t := (primitive he).dvd_of_dvd_mul_left (heq ▸ dvd_mul_right u (sigma 1 t))
  obtain ⟨v,hv⟩ := div
  refine ⟨v,hv,?_⟩
  apply Nat.eq_of_mul_eq_mul_left upos
  change u * sigma 1 t = _
  rw [heq,hv]
  unfold z
  ring

/-- Every exponent in this list forces at least one specified prime
power in the new core t. The bounds are on its exact valuation. -/
def H1 : Prop := ∀ e ∈ ([4,16,24,34,42,52,66,70,84,88] : List ℕ),
    {t : ℕ | (0 < t ∧ ¬732533 ∣ t ∧
      (∀ p ∈ t.primeFactors, 41 ≤ p ∧ Even (t.factorization p)) ∧
      ∃ v : ℕ, A003961 t = ((732533^(e+1)-1)/732532) * v ∧
        sigma 1 t = (625611 * 732541^(e-1)) * v) ∧
      (5 ∣ e+1 → t.factorization 1949 ∈ [10,12,16,18,22,28,30,36,40,42,46,52,58,60,66,70,78,82,88,96,100,102,106,108,112,120,126,130,136,138,142,148,150]) ∧
      (25 ∣ e+1 → t.factorization 97 = 2) ∧
      (35 ∣ e+1 → t.factorization 419 ∈ [4,6,12,16,22,24,28,30]) ∧
      (17 ∣ e+1 → t.factorization 101 = 2) ∧
      (43 ∣ e+1 → t.factorization 167 = 2) ∧
      (53 ∣ e+1 → t.factorization 103 = 2) ∧
      (67 ∣ e+1 → t.factorization 1873 ∈ [6,16,22,28,30,40,42,46,48,52,58,60,66,70]) ∧
      (71 ∣ e+1 → t.factorization 839 ∈ [2,6,8]) ∧
      (89 ∣ e+1 → t.factorization 173 ∈ [2,4])}.Finite

/-- The remaining exponents after stripping 5², 29⁴ and 732533^e.
Here the two prescribed multipliers are coprime, as proved above. -/
def H2 : Prop := ∀ e ∈ ([6,18,22,30,40,46,48,58,60,78,82,96,100] : List ℕ),
    {t : ℕ | 0 < t ∧ ¬732533 ∣ t ∧
      (∀ p ∈ t.primeFactors, 41 ≤ p ∧ Even (t.factorization p)) ∧
      ∃ v : ℕ, A003961 t = ((732533^(e+1)-1)/732532) * v ∧
        sigma 1 t = (625611 * 732541^(e-1)) * v}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a347391_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h₁ h₂
  let F (e t : ℕ) : Prop := 0 < t ∧ ¬732533 ∣ t ∧
      (∀ p ∈ t.primeFactors, 41 ≤ p ∧ Even (t.factorization p)) ∧
      ∃ v : ℕ, A003961 t = ((732533^(e+1)-1)/732532) * v ∧
        sigma 1 t = (625611 * 732541^(e-1)) * v
  let P (e t : ℕ) : Prop :=
      (5 ∣ e+1 → t.factorization 1949 ∈ [10,12,16,18,22,28,30,36,40,42,46,52,58,60,66,70,78,82,88,96,100,102,106,108,112,120,126,130,136,138,142,148,150]) ∧
      (25 ∣ e+1 → t.factorization 97 = 2) ∧
      (35 ∣ e+1 → t.factorization 419 ∈ [4,6,12,16,22,24,28,30]) ∧
      (17 ∣ e+1 → t.factorization 101 = 2) ∧
      (43 ∣ e+1 → t.factorization 167 = 2) ∧
      (53 ∣ e+1 → t.factorization 103 = 2) ∧
      (67 ∣ e+1 → t.factorization 1873 ∈ [6,16,22,28,30,40,42,46,48,52,58,60,66,70]) ∧
      (71 ∣ e+1 → t.factorization 839 ∈ [2,6,8]) ∧
      (89 ∣ e+1 → t.factorization 173 ∈ [2,4])
  let L : List ℕ := [4,16,24,34,42,52,66,70,84,88]
  let R : List ℕ := [6,18,22,30,40,46,48,58,60,78,82,96,100]
  let all := L ++ R
  have finite (e : ℕ) (he : e ∈ all) : {t | F e t ∧ P e t}.Finite := by
    rcases List.mem_append.mp he with left | right
    · exact h₁ e left
    · exact (h₂ e right).subset (fun t ht => ht.1)
  let make (e t : ℕ) := 5^2 * 29^4 * (732533^e * t)
  have cover : (⋃ e ∈ {x | x ∈ all}, make e '' {t | F e t ∧ P e t}).Finite :=
    all.finite_toSet.biUnion (fun e he => (finite e he).image (make e))
  apply cover.subset
  rintro m ⟨hm,h5,h29,hmEq,even,lo,hi,a,b,c⟩
  obtain ⟨d,hd,eq,rep⟩ := residual hm h5 h29 hmEq
  have h0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hd
  have heq : m.factorization 732533 = d.factorization 732533 := by
    rw [← rep,same_val h0]
  rw [heq] at even lo hi a b c
  have he := narrow even lo hi a b c (ban13 hd eq) (ban37 hd eq) (ban73 hd eq) (ban95 hd eq)
  have zero : d.factorization 29 = 0 := by
    have pv : (5^2 * 29^4 : ℕ).factorization 29 = 4 := by
      rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        (show Nat.Prime 29 by decide).factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide),zero_add]
    rw [← rep,Nat.factorization_mul (by decide) h0,Finsupp.add_apply,pv] at h29
    exact Nat.add_left_cancel (h29.trans (Nat.add_zero 4).symm)
  let t := ordCompl[732533] d
  have ht : 0 < t := Nat.ordCompl_pos _ h0
  have properties : F (d.factorization 732533) t := by
    refine ⟨ht,Nat.not_dvd_ordCompl pred_prime h0,?_,
      remove_last h0 eq rfl (lt_of_lt_of_le (by decide : 0 < 4) lo) he⟩
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have pd := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.ordCompl_dvd d 732533)
    have nep : p ≠ 732533 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl pred_prime h0 (Nat.dvd_of_mem_primeFactors hp)
    refine ⟨rough hd eq zero p pr pd,?_⟩
    unfold t
    rw [core_factorization nep]
    exact even_exponent_of_odd_sigma h0 pr (Nat.odd_iff.mp (hd.of_dvd_nat pd)) (odd_sigma eq)
  apply Set.mem_iUnion₂.mpr
  refine ⟨d.factorization 732533,List.mem_append.mpr he,t,⟨properties,?_⟩,?_⟩
  · unfold P t
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro h
      rw [core_factorization (by decide : (1949 : ℕ) ≠ 732533)]
      exact force1949 hd eq h
    · intro h
      rw [core_factorization (by decide : (97 : ℕ) ≠ 732533)]
      exact force97 hd eq h
    · intro h
      rw [core_factorization (by decide : (419 : ℕ) ≠ 732533)]
      exact force419 hd eq h
    · intro h
      rw [core_factorization (by decide : (101 : ℕ) ≠ 732533)]
      exact force101 hd eq h
    · intro h
      rw [core_factorization (by decide : (167 : ℕ) ≠ 732533)]
      exact force167 hd eq h
    · intro h
      rw [core_factorization (by decide : (103 : ℕ) ≠ 732533)]
      exact force103 hd eq h
    · intro h
      rw [core_factorization (by decide : (1873 : ℕ) ≠ 732533)]
      exact force1873 hd eq h
    · intro h
      rw [core_factorization (by decide : (839 : ℕ) ≠ 732533)]
      exact force839 hd eq h
    · intro h
      rw [core_factorization (by decide : (173 : ℕ) ≠ 732533)]
      exact force173 hd eq h
  · have er : 732533^d.factorization 732533 * t = d := Nat.ordProj_mul_ordCompl_eq_self _ _
    unfold make
    rw [er,rep]

end OMA.R_oeis_a347391_R1_H2_R1_H1_R1_H1_R1_H1_R1
