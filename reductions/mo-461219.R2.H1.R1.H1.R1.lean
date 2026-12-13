import OMAReductions.R_mo_461219_R2_H1_R1

-- Reduction mo-461219.R2.H1.R1.H1.R1 of step mo-461219.R2.H1.R1.H1
-- Credit: @winsid96

namespace OMA.R_mo_461219_R2_H1_R1_H1_R1

/-!
# Two simultaneous prime-power geometric sums

Write x=q^k. The valuation budget forces x to divide σ(m) for one
neighbor m=2x±1. Unless 2x−1 is prime, this m is composite.
We use only this part of the hypothesis.

* A support calculation first forces two prime factors greater than 3.
  For support contained in {3,p}, σ(m) would be 3x. A shorter
  geometric sum would then have to divide 2 or 4.
* Multiplying the local bounds on the q-parts forces two distinct
  prime powers exactly dividing m whose divisor sums are pure powers
  of q. We separate pairs involving 3 from pairs with both bases ≥5.
* For a pure block p^e with σ(p^e)=q^b, the inverse of q^b modulo
  p^e is 1−p. Put g=gcd(b,k), a=k/g, c=b/g and z=2 or −2 according
  to the neighbor. Then (1−p)^a ≡ z^c mod p^e and 2c<a.
  For p≥5 we get e≥6. A kernel calculation on c≤63 shows a≥129.

Thus every odd prime q<23 and every exponent k≤128 are settled here.
The two remaining problems impose simultaneous Nagell–Ljunggren
equations with explicit orders and congruences on the same neighbor.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/reductions/oeis-a247838.R1.H2.R2.lean#L30-L158 (via LTS Wiki)

lemma length_lt_repunit {x d : ℕ} (hx : 1 < x) (hd : 1 < d) :
    d < (∑ i ∈ range d, x ^ i) := by
  have hmem : 1 ∈ range d := mem_range.mpr hd
  calc
    d = ∑ i ∈ range d, (1 : ℕ) := by simp
    _ < (∑ i ∈ range d, x ^ i) := by
      apply sum_lt_sum (fun i _ => Nat.one_le_pow i x hx.le)
      exact ⟨1, hmem, by simpa⟩

lemma repunit_pos {x : ℕ} (hx : 1 < x) {d : ℕ} (hd : 0 < d) :
    0 < (∑ i ∈ range d, x ^ i) := by
  rcases eq_or_lt_of_le (show 1 ≤ d by omega) with he | he
  · simp [← he]
  · exact hd.trans (length_lt_repunit hx he)

lemma repunit_mul_length {x : ℕ} (hx : 1 < x) (a b : ℕ) :
    (∑ i ∈ range (a * b), x ^ i) = (∑ i ∈ range a, x ^ i) * (∑ i ∈ range b, (x ^ a) ^ i) := by
  have h (y d : ℕ) (hy : 1 ≤ y) : (∑ i ∈ range d, y ^ i) * (y - 1) = y ^ d - 1 := by
    exact geom_sum_mul_of_one_le hy d
  apply Nat.eq_of_mul_eq_mul_right (show 0 < x - 1 by omega)
  calc
    (∑ i ∈ range (a * b), x ^ i) * (x - 1) = x ^ (a * b) - 1 := h x (a * b) hx.le
    _ = (∑ i ∈ range b, (x ^ a) ^ i) * (x ^ a - 1) := by
      rw [pow_mul, h (x ^ a) b (Nat.one_le_pow a x hx.le)]
    _ = ((∑ i ∈ range a, x ^ i) * (∑ i ∈ range b, (x ^ a) ^ i)) * (x - 1) := by
      rw [← h x a hx.le]
      ac_rfl

lemma repunit_dvd {x a d : ℕ} (hx : 1 < x) (h : a ∣ d) :
    (∑ i ∈ range a, x ^ i) ∣ (∑ i ∈ range d, x ^ i) := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨(∑ i ∈ range b, (x ^ a) ^ i), repunit_mul_length hx a b⟩

lemma q_dvd_of_repunit_dvd {q x d E : ℕ} (hq : q.Prime) (hx : 1 < x)
    (hd : 1 < d) (h : (∑ i ∈ range d, x ^ i) ∣ q ^ E) :
    q ∣ (∑ i ∈ range d, x ^ i) := by
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hq).mp h
  have hb0 : b ≠ 0 := by
    intro he
    rw [he, pow_zero] at hb
    have := length_lt_repunit hx hd
    omega
  exact hb ▸ dvd_pow_self _ hb0

lemma repunit_dvd_not_one_mod {q x d E : ℕ} (hq : q.Prime) (ho : Odd q)
    (hx : 1 < x) (hd : 1 < d) (h : (∑ i ∈ range d, x ^ i) ∣ q ^ E) :
    (x : ZMod q) ≠ 1 := by
  let : Fact q.Prime := ⟨hq⟩
  intro h1
  have hx0 : ¬ q ∣ x := by
    rw [← ZMod.natCast_eq_zero_iff, h1]
    exact one_ne_zero
  have hxsub : q ∣ x - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hx.le, h1, Nat.cast_one, sub_self]
  have hmm := padicValNat.pow_sub_pow ho (y := 1) (x := x) hx hxsub hx0 (n := d) (by omega)
  rw [one_pow, ← show (∑ i ∈ range d, x ^ i) * (x - 1) = x ^ d - 1 from geom_sum_mul_of_one_le hx.le d,
    padicValNat.mul (repunit_pos hx (by omega)).ne' (by omega)] at hmm
  have heq : padicValNat q ((∑ i ∈ range d, x ^ i)) = padicValNat q d := by omega
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hq).mp h
  rw [hb, padicValNat.pow, padicValNat_self, mul_one] at heq
  have hbdiv : q ^ b ∣ d := by
    rw [heq]
    exact pow_padicValNat_dvd
  exact (not_le_of_gt (length_lt_repunit hx hd))
    (hb ▸ Nat.le_of_dvd (by omega) hbdiv)

lemma repunit_dvd_pow_order {q x d E : ℕ} (hq : q.Prime) (ho : Odd q)
    (hx : 1 < x) (hd : 1 < d) (h : (∑ i ∈ range d, x ^ i) ∣ q ^ E) :
    d.Prime ∧ d = orderOf (x : ZMod q) ∧ d ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hf (i : ℕ) : (((∑ i ∈ range i, x ^ i) : ℕ) : ZMod q) = ∑ j ∈ range i, (x : ZMod q) ^ j := by
    simp
  have hr0 (i : ℕ) (hi : 1 < i) (hid : i ∣ d) : (x : ZMod q) ^ i = 1 := by
    have hzi := (ZMod.natCast_eq_zero_iff _ _).2
      (q_dvd_of_repunit_dvd hq hx hi ((repunit_dvd hx hid).trans h))
    rw [hf] at hzi
    have hg := geom_sum_mul (x : ZMod q) i
    rw [hzi, zero_mul] at hg
    exact sub_eq_zero.mp hg.symm
  let s := orderOf (x : ZMod q)
  have hsd : s ∣ d := orderOf_dvd_iff_pow_eq_one.mpr (hr0 d hd dvd_rfl)
  have hs0 : 0 < s := Nat.pos_of_ne_zero (fun hz => by simp [hz, Nat.ne_of_gt (show 0 < d by omega)] at hsd)
  have hs1 : 1 < s := by
    by_contra! hle
    have hs : s = 1 := by omega
    exact repunit_dvd_not_one_mod hq ho hx hd h (orderOf_eq_one_iff.mp hs)
  obtain ⟨b, hb⟩ := hsd
  have hb1 : b = 1 := by
    by_contra hne
    have hb2 : 1 < b := by
      have hb0 : b ≠ 0 := by
        intro hz
        simp [hz] at hb
        omega
      omega
    have hh : (∑ i ∈ range b, (x ^ s) ^ i) ∣ q ^ E := by
      apply dvd_trans _ h
      rw [hb, repunit_mul_length hx]
      exact dvd_mul_left _ _
    have hxx : 1 < x ^ s := one_lt_pow₀ hx hs0.ne'
    exact repunit_dvd_not_one_mod hq ho hxx hb2 hh (by
      rw [Nat.cast_pow]
      exact pow_orderOf_eq_one _)
  have hds : d = s := by simp [hb1] at hb; exact hb
  have hp : d.Prime := Nat.prime_def_lt.mpr ⟨by omega, fun r hr hdv => by
    by_contra hr1
    have hr2 : 1 < r := by
      have hr0' : r ≠ 0 := by
        intro h0
        subst r
        simp at hdv
        omega
      omega
    have hsr : s ∣ r := orderOf_dvd_iff_pow_eq_one.mpr (hr0 r hr2 hdv)
    have := Nat.le_of_dvd (show 0 < r by omega) hsr
    omega⟩
  have hne : (x : ZMod q) ≠ 0 := by
    intro hn
    have := hr0 d hd dvd_rfl
    rw [hn, zero_pow (show d ≠ 0 by omega)] at this
    exact zero_ne_one this
  refine ⟨hp, hds, ?_⟩
  rw [hds]
  apply orderOf_dvd_iff_pow_eq_one.mpr
  simpa using FiniteField.pow_card_sub_one_eq_one (x : ZMod q) hne

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/mo-491669.lean#L4105-L4122 (via LTS Wiki)
lemma sigma_gt {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) : n + 1 < sigma 1 n := by
  have hmf : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf1 : 1 < n.minFac := (Nat.minFac_prime (by omega)).one_lt
  have hmfn : n.minFac ≠ n := fun h => hnp (h ▸ Nat.minFac_prime (by omega))
  have hmfle : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) hmfn
  rw [sigma_one_apply]
  have hsub : ({1, n.minFac, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨hmf, by omega⟩
    · exact ⟨dvd_refl _, by omega⟩
  have := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton] at this
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/OeisA245212.conjecture.R1.H2.R2.H2.R1.H1.lean#L55-L133 (via LTS Wiki)
lemma geometric_mod_two {a : ℕ} (ha : a%2=1) (t : ℕ) :
    (∑ i ∈ range t, a ^ i) % 2 = t%2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [sum_range_succ] at *
    rw [Nat.add_mod,ih,Nat.pow_mod,ha,one_pow]
    omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R1.H2.R1.H1.lean#L31-L43 (via LTS Wiki)
lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_lt.le]
  exact Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H1.lean#L60-L64 (via LTS Wiki)
lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  have h := sigma_prime_pow_mul_pred_add_one hp e
  rw [pow_succ] at h
  omega

lemma bound_five {p e : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    4 * σ 1 (p ^ e) < 5 * p ^ e := by
  have hs := sigma_prime_pow_mul_pred_lt hp e
  by_contra! he
  have hl := Nat.mul_le_mul_right (p-1) he
  have h' := congrArg (fun x : ℕ => p^e*x) (Nat.sub_add_cancel hp.pos)
  nlinarith only [hl,hs,h',Nat.mul_le_mul_left (p^e) h5]

lemma bound_three (e : ℕ) :
    2 * σ 1 (3 ^ e) + 1 = 3 * 3 ^ e := by
  have h := sigma_prime_pow_mul_pred_add_one Nat.prime_three e
  rw [pow_succ'] at h
  omega

lemma small_base {p e q b : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hq : q.Prime) (hq5 : 5 ≤ q) (eq : σ 1 (p ^ e) = 2 * q ^ b) :
    10 ≤ p := by
  have he : 2 ∣ e+1 := by
    have ht := geometric_mod_two (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) (e+1)
    rw [← sigma_one_apply_prime_pow hp, eq] at ht
    omega
  have hd := repunit_dvd hp.one_lt he
  rw [← sigma_one_apply_prime_pow (i:=e) hp, eq] at hd
  change (∑ i ∈ range (1+1), p ^ i) ∣ 2*q^b at hd
  simp only [sum_range_succ, range_zero, sum_empty, pow_zero, zero_add, pow_one] at hd
  by_contra! hlt
  interval_cases p <;> norm_num at hp
  · have h : 3 ∣ 2*q^b := dvd_trans (by decide : 3 ∣ 1+5) hd
    have h3 := Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp h).resolve_left (by decide))
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3
    omega
  · have h : 2*2 ∣ 2*q^b := dvd_trans (by decide : 2*2 ∣ 1+7) hd
    have h2 := Nat.prime_two.dvd_of_dvd_pow ((Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp h)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2
    omega

/-- A block with nontrivial cofactor loses uniformly, more so if q ≥ 5. -/
lemma block_bounds {p e q b : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hq : q.Prime) (hd : q^b ∣ σ 1 (p^e)) (ne : σ 1 (p^e) ≠ q^b) :
    8 * q^b ≤ 5 * p^e ∧ (5 ≤ q → 9 * q^b ≤ 5 * p^e) := by
  obtain ⟨c,hc⟩ := hd
  have hs := bound_five (e:=e) hp h5
  have pos : 0 < σ 1 (p^e) := sigma_pos_iff.mpr (pow_pos hp.pos _)
  have c2 : 2 ≤ c := by
    by_contra! hlt
    interval_cases c <;> simp_all
  have hh := Nat.mul_le_mul_left (q^b) c2
  refine ⟨by omega, ?_⟩
  intro hq5
  by_cases he : c = 2
  · have eq : σ 1 (p^e) = 2*q^b := by rw [hc,he,mul_comm]
    have h10 := small_base hp h5 hq hq5 eq
    have lt := sigma_prime_pow_mul_pred_lt hp e
    rw [eq] at lt
    by_contra! hneg
    have hl := Nat.mul_le_mul_right (p-1) hneg.le
    have h' := congrArg (fun x : ℕ => p^e*x) (Nat.sub_add_cancel hp.pos)
    nlinarith only [hl,lt,h',Nat.mul_le_mul_left (p^e) h10]
  · have h3 := Nat.mul_le_mul_left (q^b) (show 3 ≤ c by omega)
    omega

/-- If the only possible prime divisors are 3 and p, the ratio 3/2
would force the shorter geometric sum in p to divide 2 or 4. -/
lemma no_three_halves {m x d p e : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (hx : Odd x)
    (side : m+1 = 2*x ∨ m = 2*x+1) (hm : m = 3^d * p^e)
    (hσ : σ 1 (3^d) * σ 1 (p^e) = 3*x) : False := by
  let T := ∑ i ∈ range e, p^i
  have hY : σ 1 (p^e) = T + p^e := by
    rw [sigma_one_apply_prime_pow hp, sum_range_succ]
  have hS : σ 1 (p^e) = p*T+1 := by
    rw [sigma_one_apply_prime_pow hp, sum_range_succ', mul_sum]
    simp [pow_succ']
  have eq : 3*3^d*T + 3*m = 6*x + σ 1 (p^e) := by
    rw [hm]
    have h := congrArg (fun t : ℕ => t * σ 1 (p^e)) (bound_three d)
    have h' := congrArg (fun t : ℕ => 3*3^d*t) hY
    nlinarith only [hσ,h,h']
  have ht : 6 ≤ T := by
    by_cases h0 : e = 0
    · have hz : T = 0 := by simp [T,h0]
      simp only [hz,mul_zero] at hS eq
      omega
    by_cases h1 : e = 1
    · have hz : T = 1 := by simp [T,h1]
      rw [hz,mul_one] at hS
      have hodd : Odd (σ 1 (p^e)) := (Nat.odd_mul.mp (hσ.symm ▸ (show Odd (3*x) from
        (show Odd (3:ℕ) by decide).mul hx))).2
      have := Nat.odd_iff.mp hodd
      have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      omega
    have hsub : range 2 ⊆ range e := range_mono (by omega)
    have le := sum_le_sum_of_subset (f:=fun i => p^i) hsub
    change (∑ i ∈ range 2, p ^ i) ≤ T at le
    norm_num [sum_range_succ] at le
    omega
  rcases lt_trichotomy (3*3^d) p with h|h|h
  · have h' := Nat.mul_le_mul_right T (show 3*3^d+1 ≤ p by omega)
    rw [add_mul,one_mul] at h'
    omega
  · rw [h] at eq
    omega
  · have h' := Nat.mul_le_mul_right T (show p+1 ≤ 3*3^d by omega)
    rw [add_mul,one_mul] at h'
    omega

lemma small_support {m x d p e : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (hx : Odd x) (hl : 9 ≤ x)
    (side : m+1 = 2*x ∨ m = 2*x+1) (hcomp : ¬ m.Prime) (hd : x ∣ σ 1 m)
    (hm : m = 3^d * p^e) (hs : σ 1 m = σ 1 (3^d) * σ 1 (p^e)) : False := by
  have lower := sigma_gt (by omega : 1 < m) hcomp
  have upper : 8 * σ 1 m ≤ 15 * m := by
    have a := bound_three d
    have b := bound_five (e:=e) hp h5
    rw [hs,hm]
    nlinarith only [Nat.mul_le_mul (show 2 * σ 1 (3^d) ≤ 3 * 3^d by omega) b.le]
  obtain ⟨c,hc⟩ := hd
  have c3 : c = 3 := by
    have hc2 : 2*x < x*c := by omega
    have hc4 : x*c < 4*x := by omega
    by_contra hn
    rcases lt_or_gt_of_ne hn with ht|ht
    · nlinarith only [hc2,Nat.mul_le_mul_left x (show c ≤ 2 by omega)]
    · nlinarith only [hc4,Nat.mul_le_mul_left x (show 4 ≤ c by omega)]
  exact no_three_halves hp h5 hx side hm (hs.symm.trans (by rw [hc,c3,mul_comm]))

lemma two_losses (s : Finset ℕ) (V D : ℕ → ℕ) {a b : ℕ}
    (pos : 0 < b) (le : b ≤ a) (hs : 2 ≤ s.card)
    (h : ∀ p ∈ s, a * V p ≤ b * D p) :
    a^2 * ∏ p ∈ s, V p ≤ b^2 * ∏ p ∈ s, D p := by
  have hprod := prod_le_prod (fun i _ => Nat.zero_le (a * V i)) h
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const] at hprod
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hs
  rw [ht,pow_add,pow_add] at hprod
  apply le_of_mul_le_mul_left _ (pow_pos pos t)
  calc
    _ = a^2 * b^t * ∏ p ∈ s, V p := by ring
    _ ≤ a^2 * a^t * ∏ p ∈ s, V p :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le t))
    _ ≤ _ := hprod.trans_eq (by ring)

lemma erase_three {m : ℕ} (f : ℕ → ℕ) (h : f 1 = 1) :
    (∏ p ∈ m.primeFactors, f (p ^ m.factorization p)) =
      f (3 ^ m.factorization 3) *
      ∏ p ∈ m.primeFactors.erase 3, f (p ^ m.factorization p) := by
  by_cases hm : 3 ∈ m.primeFactors
  · rw [mul_comm, prod_erase_mul _ _ hm]
  · have h0 : m.factorization 3 = 0 := by
      by_contra hne
      exact hm (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hne)
    rw [erase_eq_of_notMem hm,h0,pow_zero,h,one_mul]

lemma product_sigma {m : ℕ} (hm : m ≠ 0) :
    σ 1 m = ∏ p ∈ m.primeFactors, σ 1 (p ^ m.factorization p) := by
  simpa only [Nat.prod_factorization_eq_prod_primeFactors] using
    isMultiplicative_sigma.multiplicative_factorization (σ 1) hm

lemma product_part {m : ℕ} (hm : m ≠ 0) (q : ℕ) :
    q^(σ 1 m).factorization q =
      ∏ p ∈ m.primeFactors, q^(σ 1 (p ^ m.factorization p)).factorization q := by
  have nz (p : ℕ) (hp : p ∈ m.primeFactors) :
      σ 1 (p ^ m.factorization p) ≠ 0 :=
    (sigma_pos_iff.mpr (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)).ne'
  rw [product_sigma hm, Nat.factorization_prod_apply nz, prod_pow_eq_pow_sum]

lemma at_least_five {m p : ℕ} (hm : Odd m) (h : p ∈ m.primeFactors.erase 3) :
    p.Prime ∧ 5 ≤ p := by
  obtain ⟨ne,hp⟩ := mem_erase.mp h
  obtain ⟨pp,hd,-⟩ := Nat.mem_primeFactors.mp hp
  refine ⟨pp,?_⟩
  have hp2 := pp.two_le
  have he := Nat.odd_iff.mp hm
  have ho := Nat.odd_iff.mp (pp.odd_of_ne_two (by rintro rfl; omega))
  omega

lemma many {m x : ℕ} (hm : Odd m) (hx : Odd x) (hl : 9 ≤ x)
    (side : m+1 = 2*x ∨ m = 2*x+1) (hcomp : ¬ m.Prime) (hd : x ∣ σ 1 m) :
    2 ≤ (m.primeFactors.erase 3).card := by
  have fm : m = 3^m.factorization 3 * ∏ p ∈ m.primeFactors.erase 3, p^m.factorization p :=
    (Nat.prod_primeFactors_pow_factorization hm.pos.ne').trans (erase_three (fun n => n) rfl)
  have fs := (product_sigma hm.pos.ne').trans (erase_three (σ 1) (by simp))
  by_contra! h
  have hc : (m.primeFactors.erase 3).card = 0 ∨ (m.primeFactors.erase 3).card = 1 := by omega
  rcases hc with he|he
  · rw [card_eq_zero.mp he,prod_empty] at fm fs
    exact small_support (d:=m.factorization 3) (e:=0) (by norm_num : Nat.Prime 5)
      le_rfl hx hl side hcomp hd (by simpa using fm) (by simpa using fs)
  · obtain ⟨p,hp⟩ := card_eq_one.mp he
    obtain ⟨pp,p5⟩ := at_least_five (p:=p) hm (by rw [hp]; simp)
    rw [hp,prod_singleton] at fm fs
    exact small_support pp p5 hx hl side hcomp hd fm fs

/-- On the neighbor carrying q^k, some p ≥ 5 must have a *pure*
geometric sum. The valuation at 3 may be arbitrarily large. -/
lemma pure {m q k : ℕ} (hm : Odd m) (hq : q.Prime) (ho : Odd q) (hk : 2 ≤ k)
    (side : m+1 = 2*q^k ∨ m = 2*q^k+1) (hcomp : ¬ m.Prime)
    (hd : q^k ∣ σ 1 m) :
    ∃ p ∈ m.primeFactors.erase 3,
      σ 1 (p ^ m.factorization p) =
        q^(σ 1 (p ^ m.factorization p)).factorization q := by
  have h3 : 3 ≤ q := by
    have := hq.two_le
    have := Nat.odd_iff.mp ho
    omega
  have hl : 9 ≤ q^k :=
    (show 9 ≤ q^2 from Nat.pow_le_pow_left h3 2).trans (Nat.pow_le_pow_right hq.pos hk)
  have hs := many hm ho.pow hl side hcomp hd
  let s := m.primeFactors.erase 3
  let D := fun p : ℕ => p ^ m.factorization p
  let U := fun y : ℕ => q^(σ 1 y).factorization q
  let V := fun p : ℕ => U (D p)
  have mprod : m = D 3 * ∏ p ∈ s, D p :=
    (Nat.prod_primeFactors_pow_factorization hm.pos.ne').trans (erase_three (fun n => n) rfl)
  have up : U m = U (D 3) * ∏ p ∈ s, V p :=
    (product_part hm.pos.ne' q).trans (erase_three U (by simp [U]))
  have lb : q^k ≤ U m := Nat.pow_le_pow_right hq.pos
    ((hq.pow_dvd_iff_le_factorization (sigma_pos_iff.mpr hm.pos).ne').mp hd)
  by_contra! none
  have loss (p : ℕ) (h : p ∈ s) :
      8 * V p ≤ 5 * D p ∧ (5 ≤ q → 9 * V p ≤ 5 * D p) := by
    obtain ⟨pp,hp⟩ := at_least_five hm h
    exact block_bounds pp hp hq (Nat.ordProj_dvd _ _) (none p h)
  by_cases he : q = 3
  · have h0 : m.factorization 3 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have hh : 3 ∣ q^k := he ▸ dvd_pow_self _ (by omega)
      omega
    have d3 : D 3 = 1 := by simp [D,h0]
    have u3 : U (D 3) = 1 := by simp [d3,U]
    have hs8 := two_losses s V D (by decide : 0<5) (by decide : 5 ≤ 8)
      hs (fun p h => (loss p h).1)
    rw [u3,one_mul] at up
    rw [d3,one_mul] at mprod
    rw [← up,← mprod] at hs8
    omega
  · have h5 : 5 ≤ q := by have := Nat.odd_iff.mp ho; omega
    have hs9 := two_losses s V D (by decide : 0<5) (by decide : 5 ≤ 9)
      hs (fun p h => (loss p h).2 h5)
    have hu : 2*U (D 3) ≤ 3*D 3 := by
      have h := Nat.le_of_dvd (sigma_pos_iff.mpr (pow_pos (by decide : 0<3)
        (m.factorization 3)) : 0 < σ 1 (3^m.factorization 3)) (Nat.ordProj_dvd _ q)
      have := bound_three (m.factorization 3)
      dsimp [D,U]
      omega
    have hx : 162 * U m ≤ 75 * m := by
      rw [up,mprod]
      nlinarith only [Nat.mul_le_mul hu hs9]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/reductions/oeis-a247838.R1.H2.R2.lean#L161-L184 (via LTS Wiki)
lemma shape {m p q b : ℕ} (hm : Odd m) (hq : q.Prime) (ho : Odd q) (h : p ∈ m.primeFactors)
    (eq : σ 1 (p ^ m.factorization p) = q ^ b) :
    0 < b ∧ 3 ≤ m.factorization p + 1 ∧ (m.factorization p + 1).Prime ∧
    m.factorization p + 1 = orderOf (p : ZMod q) ∧ m.factorization p + 1 ∣ q - 1 ∧
    5 ≤ q := by
  have he : 0 < m.factorization p := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ h))
  have pp := Nat.prime_of_mem_primeFactors h
  have ph := Nat.dvd_of_mem_primeFactors h
  have po : Odd p := pp.odd_of_ne_two (by rintro rfl; exact hm.not_two_dvd_nat ph)
  rw [sigma_one_apply_prime_pow pp] at eq
  have hb : 0 < b := by
    have := length_lt_repunit pp.one_lt (show 1 < m.factorization p + 1 by omega)
    by_contra! h0
    rw [show b=0 by omega,pow_zero] at eq
    omega
  have r := repunit_dvd_pow_order hq ho pp.one_lt (show 1 < m.factorization p + 1 by omega)
    (dvd_of_eq eq)
  have hr := geometric_mod_two (Nat.odd_iff.mp po) (m.factorization p + 1)
  rw [eq, Nat.odd_iff.mp (ho.pow : Odd (q^b))] at hr
  have h3 : 3 ≤ m.factorization p + 1 := by omega
  have hq2 := hq.two_le
  have hq1 := Nat.le_of_dvd (by omega : 0 < q-1) r.2.2
  have := Nat.odd_iff.mp ho
  exact ⟨hb,h3,r.1,r.2.1,r.2.2,by omega⟩

lemma no_pair {m x p r a b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (h5 : 5 ≤ p) (h7 : 7 ≤ r) (hx : 25 ≤ x)
    (side : m+1 = 2*x ∨ m = 2*x+1) (hc : ¬ m.Prime)
    (hd : x ∣ σ 1 m) (hm : m = p^a * r^b) (hs : σ 1 m = σ 1 (p^a) * σ 1 (r^b)) :
    False := by
  have hy : 6 * σ 1 (r ^ b) < 7 * r ^ b := by
    have h := sigma_prime_pow_mul_pred_lt hr b
    by_contra! he
    have hl := Nat.mul_le_mul_right (r-1) he
    have h' := congrArg (fun z : ℕ => r^b*z) (Nat.sub_add_cancel hr.pos)
    nlinarith only [hl,h,h',Nat.mul_le_mul_left (r^b) h7]
  have up : 24*σ 1 m ≤ 35*m := by
    rw [hs,hm]
    nlinarith only [Nat.mul_le_mul (bound_five (e:=a) hp h5).le hy.le]
  have low := sigma_gt (by omega : 1 < m) hc
  obtain ⟨c,hc'⟩ := hd
  by_cases h : c ≤ 2
  · have := Nat.mul_le_mul_left x h
    omega
  · have := Nat.mul_le_mul_left x (show 3 ≤ c by omega)
    omega

lemma nonpure_three {d q b : ℕ} (ho : Odd q)
    (hd : q^b ∣ σ 1 (3^d)) (ne : σ 1 (3^d) ≠ q^b) :
    2 * q^b ≤ 3^d := by
  obtain ⟨c,hc⟩ := hd
  have hs := bound_three d
  have c3 : 3 ≤ c := by
    by_contra! hlt
    interval_cases c
    · simp at hc
    · exact ne (by simpa using hc)
    · have h2 : 2 ∣ d+1 := by
        have h := geometric_mod_two (by decide : (3:ℕ)%2=1) (d+1)
        rw [← sigma_one_apply_prime_pow Nat.prime_three, hc] at h
        omega
      have h4 := repunit_dvd (by decide : (1:ℕ)<3) h2
      rw [← sigma_one_apply_prime_pow (i:=d) Nat.prime_three,hc] at h4
      norm_num [sum_range_succ] at h4
      have := Nat.odd_iff.mp (ho.pow : Odd (q^b))
      omega
  have := Nat.mul_le_mul_left (q^b) c3
  omega

lemma one_loss (s : Finset ℕ) (V D : ℕ → ℕ) (hs : 1 ≤ s.card)
    (h : ∀ p ∈ s, 8 * V p ≤ 5 * D p) :
    8 * ∏ p ∈ s, V p ≤ 5 * ∏ p ∈ s, D p := by
  by_cases h2 : 2 ≤ s.card
  · have := two_losses s V D (by decide : 0 < 5) (by decide : 5 ≤ 8) h2 h
    omega
  · obtain ⟨p,hp⟩ := card_eq_one.mp (show s.card=1 by omega)
    rw [hp,prod_singleton,prod_singleton]
    exact h p (by simp [hp])

lemma erase_two {m p : ℕ} (hp : p ∈ m.primeFactors.erase 3)
    (f : ℕ → ℕ) (h : f 1 = 1) :
    (∏ y ∈ m.primeFactors, f (y ^ m.factorization y)) =
      f (3 ^ m.factorization 3) * f (p ^ m.factorization p) *
        ∏ y ∈ (m.primeFactors.erase 3).erase p, f (y ^ m.factorization y) := by
  rw [erase_three f h, mul_assoc, mul_prod_erase _ (fun y => f (y ^ m.factorization y)) hp]

/-- Some other prime (now possibly 3) must also give a pure q-power. -/
lemma second {m q k p b : ℕ} (hm : Odd m) (hq : q.Prime) (ho : Odd q) (hk : 2 ≤ k)
    (side : m+1 = 2*q^k ∨ m = 2*q^k+1) (hcomp : ¬ m.Prime) (hd : q^k ∣ σ 1 m)
    (hp : p ∈ m.primeFactors.erase 3) (eq : σ 1 (p ^ m.factorization p) = q ^ b) :
    ∃ r ∈ m.primeFactors, r ≠ p ∧
      σ 1 (r ^ m.factorization r) = q^(σ 1 (r ^ m.factorization r)).factorization q := by
  have h5 := (shape hm hq ho (mem_of_mem_erase hp) eq).2.2.2.2.2
  have hl : 25 ≤ q^k :=
    (show 25 ≤ q^2 from Nat.pow_le_pow_left h5 2).trans (Nat.pow_le_pow_right hq.pos hk)
  let s := (m.primeFactors.erase 3).erase p
  let D := fun z : ℕ => z ^ m.factorization z
  let U := fun y : ℕ => q^(σ 1 y).factorization q
  let V := fun z : ℕ => U (D z)
  have hs : 1 ≤ s.card := by
    have := many hm ho.pow (by omega) side hcomp hd
    unfold s
    rw [card_erase_of_mem hp]
    omega
  have mprod : m = D 3 * D p * ∏ y ∈ s, D y :=
    (Nat.prod_primeFactors_pow_factorization hm.pos.ne').trans (erase_two hp (fun n => n) rfl)
  have up : U m = U (D 3) * V p * ∏ y ∈ s, V y :=
    (product_part hm.pos.ne' q).trans (erase_two hp U (by simp [U]))
  have lb : q^k ≤ U m := Nat.pow_le_pow_right hq.pos
    ((hq.pow_dvd_iff_le_factorization (sigma_pos_iff.mpr hm.pos).ne').mp hd)
  obtain ⟨pp,p5⟩ := at_least_five hm hp
  have vp : 4*V p ≤ 5*D p := by
    have le : V p ≤ σ 1 (D p) :=
      Nat.le_of_dvd (sigma_pos_iff.mpr (pow_pos pp.pos _)) (Nat.ordProj_dvd _ _)
    exact (Nat.mul_le_mul_left _ le).trans (bound_five pp p5).le
  by_contra! none
  have loss (r : ℕ) (hr : r ∈ s) : 8 * V r ≤ 5 * D r := by
    obtain ⟨ne,hr'⟩ := mem_erase.mp hr
    obtain ⟨pr,r5⟩ := at_least_five hm hr'
    exact (block_bounds pr r5 hq (Nat.ordProj_dvd _ _) (none r (mem_of_mem_erase hr') ne)).1
  by_cases h3 : 3 ∈ m.primeFactors
  · have hu : 2*U (D 3) ≤ D 3 :=
      nonpure_three ho (Nat.ordProj_dvd _ _) (none 3 h3 (by omega))
    have hx : 64 * U m ≤ 25 * m := by
      rw [up,mprod]
      nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul hu vp) (one_loss s V D hs loss)]
    omega
  · have h0 : m.factorization 3 = 0 := by
      by_contra hn
      exact h3 (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hn)
    have d3 : D 3 = 1 := by simp [D,h0]
    rw [d3,one_mul] at mprod
    rw [d3,show U 1 = 1 by simp [U],one_mul] at up
    by_cases h2 : 2 ≤ s.card
    · have ht := two_losses s V D (by decide : 0<5) (by decide : 5≤8) h2 loss
      have hx : 256 * U m ≤ 125 * m := by
        rw [up,mprod]
        nlinarith only [Nat.mul_le_mul vp ht]
      omega
    obtain ⟨r,hr⟩ := card_eq_one.mp (show s.card=1 by omega)
    have hin : r ∈ s := by simp [hr]
    obtain ⟨ne,hr'⟩ := mem_erase.mp hin
    obtain ⟨pr,r5⟩ := at_least_five hm hr'
    have sp : σ 1 m = σ 1 (D 3) * σ 1 (D p) * ∏ y ∈ s, σ 1 (D y) :=
      (product_sigma hm.pos.ne').trans (erase_two hp (σ 1) (by simp))
    rw [hr,prod_singleton] at mprod sp
    rw [d3,show σ 1 1 = 1 by simp,one_mul] at sp
    have op := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
    have or' := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
    by_cases h7 : 7 ≤ r
    · exact no_pair pp pr p5 h7 hl side hcomp hd mprod sp
    · rw [mul_comm] at mprod sp
      exact no_pair pr pp r5 (by omega) hl side hcomp hd mprod sp

/-- At an exact block p^e the inverse of q^b modulo p^e is 1−p.
Compare that inverse with the signed inverse of q^k from the neighbor. -/
lemma link {m p q k b : ℕ} {z : ℤ} (hp : p ∈ m.primeFactors)
    (eq : σ 1 (p ^ m.factorization p) = q ^ b)
    (side : z * (q:ℤ)^k ≡ 1 [ZMOD (m:ℤ)]) :
    (1-(p:ℤ))^(k / b.gcd k) ≡ z^(b / b.gcd k) [ZMOD (p:ℤ)^m.factorization p] ∧
    (p:ℤ) ∣ z^(b / b.gcd k)-1 := by
  let e := m.factorization p
  have he : 0 < e := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))
  have hpow : (p:ℤ)^e ∣ (m:ℤ) := by exact_mod_cast Nat.ordProj_dvd m p
  have pp := Nat.prime_of_mem_primeFactors hp
  have hs := sigma_prime_pow_mul_pred_add_one pp e
  change σ 1 (p^e) = q^b at eq
  rw [eq,pow_succ] at hs
  have hs' : (q:ℤ)^b * ((p:ℤ)-1) + 1 = (p:ℤ)^e * p := by
    zify [pp.pos] at hs
    exact hs
  have hx : (q:ℤ)^b * (1-p) ≡ 1 [ZMOD (p:ℤ)^e] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨p,by linarith only [hs']⟩
  let a := k / b.gcd k
  let c := b / b.gcd k
  have ha : b*a = k*c := by
    calc
      b*a = (c*b.gcd k)*a := by rw [show c*b.gcd k=b from Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
      _ = (a*b.gcd k)*c := by ring
      _ = k*c := by rw [show a*b.gcd k=k from Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  have hu := hx.pow a
  have hv := (side.of_dvd hpow).pow c
  rw [mul_pow,one_pow,← pow_mul,ha] at hu
  rw [mul_pow,one_pow,← pow_mul] at hv
  have rel : (1-(p:ℤ))^a ≡ z^c [ZMOD (p:ℤ)^e] := by
    calc
      _ = (1-(p:ℤ))^a * 1 := (mul_one _).symm
      _ ≡ (1-(p:ℤ))^a * (z^c * (q:ℤ)^(k*c)) [ZMOD (p:ℤ)^e] := hv.symm.mul_left _
      _ = z^c * ((q:ℤ)^(k*c) * (1-(p:ℤ))^a) := by ring
      _ ≡ z^c * 1 [ZMOD (p:ℤ)^e] := hu.mul_left _
      _ = z^c := mul_one _
  refine ⟨rel,Int.modEq_iff_dvd.mp ?_⟩
  have ht : (1-(p:ℤ)) ≡ 1 [ZMOD (p:ℤ)] := by simp [Int.modEq_iff_dvd]
  have ht' := ht.pow a
  rw [one_pow] at ht'
  exact ht'.symm.trans (rel.of_dvd (dvd_pow_self _ he.ne'))

lemma at_least_three {p b k : ℕ} {z : ℤ} (hp : 5 ≤ p) (hb : 0 < b)
    (hz : z = 2 ∨ z = -2) (hd : (p:ℤ) ∣ z^(b / b.gcd k)-1) :
    3 ≤ b / b.gcd k := by
  have hl := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_left b k))
    (Nat.gcd_pos_of_pos_left k hb)
  by_contra! ht
  have h : b / b.gcd k = 1 ∨ b / b.gcd k = 2 := by omega
  have h3 : (p:ℤ) ∣ 3 := by
    rcases hz with rfl|rfl <;> rcases h with h|h <;> rw [h] at hd <;> norm_num at hd
    · exact dvd_trans hd (one_dvd _)
    · exact hd
    · simpa using hd
    · exact hd
  have : p ∣ 3 := by exact_mod_cast h3
  have := Nat.le_of_dvd (by decide : 0<3) this
  omega

/-- For a pure block D=p^e put Q=σ(D). The complement m/D is
congruent to ±p modulo Q, and cannot be p by exactness. -/
lemma complement {m x Q p D t : ℕ} (hd : Q ∣ x) (hQ : 0 < Q)
    (hs : m+1 = 2*x ∨ m = 2*x+1) (ht : m = D*t) (ne : t ≠ p)
    (h : Q * (p-1) + 1 = D*p) : Q ≤ t+p := by
  have mul : D*p ≡ 1 [MOD Q] := by
    rw [← h]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right Q (p-1))).add_right 1
  have ht' : m*p ≡ t [MOD Q] := by
    rw [ht,mul_right_comm]
    simpa using mul.mul_right t
  have h2x : 2*x ≡ 0 [MOD Q] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)
  by_contra! hn
  rcases hs with hs | hs
  · have ht0 : t+p ≡ 0 [MOD Q] := by
      calc
        _ ≡ m*p+p [MOD Q] := ht'.symm.add_right _
        _ = (m+1)*p := by ring
        _ ≡ 0 [MOD Q] := by rw [hs]; simpa using h2x.mul_right p
    have hz := ht0.eq_of_lt_of_lt hn hQ
    omega
  · have htp : t ≡ p [MOD Q] := by
      apply ht'.symm.trans
      rw [hs]
      simpa using (h2x.add_right 1).mul_right p
    exact ne (htp.eq_of_lt_of_lt (by omega) (by omega))

lemma exponent_gap {m p q k b : ℕ} {z : ℤ} (hm : Odd m) (hq : q.Prime) (ho : Odd q)
    (hk : 2 ≤ k) (hp : p ∈ m.primeFactors)
    (eq : σ 1 (p ^ m.factorization p) = q ^ b)
    (side : m+1 = 2*q^k ∨ m = 2*q^k+1) (hz : z=2 ∨ z= -2)
    (hs : z * (q:ℤ)^k ≡ 1 [ZMOD (m:ℤ)]) :
    2*b < k := by
  obtain ⟨hb,he,-,-,-,h5⟩ := shape hm hq ho hp eq
  have pp := Nat.prime_of_mem_primeFactors hp
  have p3 : 3 ≤ p := by
    have := pp.two_le
    have h2 : p ≠ 2 := by
      rintro rfl
      exact hm.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    omega
  let D := p ^ m.factorization p
  have p2 : p^2 ≤ D := Nat.pow_le_pow_right pp.pos (by omega)
  have hD : D ≤ q^b := by
    rw [← eq,sigma_one_apply_prime_pow pp,sum_range_succ]
    unfold D
    omega
  have h3D : 2 * q^b ≤ 3 * D := by
    have h := sigma_prime_pow_mul_pred_lt pp (m.factorization p)
    rw [eq] at h
    by_contra! he'
    have hl := Nat.mul_le_mul_right (p-1) he'.le
    have h' := congrArg (fun z : ℕ => D*z) (Nat.sub_add_cancel pp.pos)
    change q^b * (p-1) < D*p at h
    nlinarith only [hl,h,h',Nat.mul_le_mul_left D p3]
  have hx : 25 ≤ q^k :=
    (show 25 ≤ q^2 from Nat.pow_le_pow_left h5 2).trans (Nat.pow_le_pow_right hq.pos hk)
  obtain ⟨t,ht⟩ := (show D ∣ m from Nat.ordProj_dvd m p)
  have nt : t ≠ p := by
    intro ht'
    apply Nat.pow_succ_factorization_not_dvd hm.pos.ne' pp
    rw [pow_succ]
    rw [ht'] at ht
    exact dvd_of_eq ht.symm
  have dm : D ≤ m := Nat.le_of_dvd hm.pos (Nat.ordProj_dvd m p)
  have bk : b ≤ k := by
    by_contra! h
    have no := Nat.pow_le_pow_right hq.pos (show k+1 ≤ b by omega)
    rw [pow_succ'] at no
    have := Nat.mul_le_mul_right (q^k) h5
    omega
  have tmp := sigma_prime_pow_mul_pred_add_one pp (m.factorization p)
  rw [pow_succ,eq] at tmp
  have rem := complement (pow_dvd_pow q bk) (pow_pos hq.pos _) side ht nt tmp
  have pQ : 3*p ≤ q^b := (show 3*p ≤ p^2 by nlinarith).trans (p2.trans hD)
  have h3t : 2 * q^b ≤ 3 * t := by omega
  have ll : 4 * q^(2*b) ≤ 9 * m := by
    rw [ht,mul_comm 2 b,pow_mul]
    nlinarith only [Nat.mul_le_mul h3D h3t]
  have ge : 2*b ≤ k := by
    by_contra! h
    have no := Nat.pow_le_pow_right hq.pos (show k+1 ≤ 2*b by omega)
    rw [pow_succ'] at no
    have := Nat.mul_le_mul_right (q^k) h5
    omega
  refine lt_of_le_of_ne ge ?_
  intro heq
  have rel := (link hp eq hs).1
  have hg : b.gcd k = b := Nat.gcd_eq_left (by rw [← heq]; exact dvd_mul_left _ _)
  have hkb : k/b = 2 := by rw [← heq,Nat.mul_div_cancel _ hb]
  rw [hg,hkb,Nat.div_self hb,pow_one] at rel
  have hd := Int.modEq_iff_dvd.mp rel.symm
  have hd' : (p:ℤ)^2 ∣ (1-(p:ℤ))^2-z :=
    dvd_trans (pow_dvd_pow _ (show 2 ≤ m.factorization p by omega)) hd
  have hp3 : (3:ℤ) ≤ p := by exact_mod_cast p3
  have ht' : 0 < (1-(p:ℤ))^2-z ∧ (1-(p:ℤ))^2-z < (p:ℤ)^2 := by
    rcases hz with rfl|rfl <;> constructor <;> nlinarith
  exact (not_le.mpr ht'.2) (Int.le_of_dvd ht'.1 hd')

lemma gap_size {a c e p : ℕ} {z : ℤ} (hp : 3 ≤ p)
    (hz : z=2 ∨ z= -2) (hc : 1 ≤ c) (ha : 2*c < a)
    (rel : (1-(p:ℤ))^a ≡ z^c [ZMOD (p:ℤ)^e]) :
    e < a := by
  have hz' : z.natAbs=2 := by rcases hz with rfl|rfl <;> decide
  have hp' : (1-(p:ℤ)).natAbs = p-1 := by omega
  have neq : z^c ≠ (1-(p:ℤ))^a := by
    intro eq
    have h := congrArg Int.natAbs eq
    rw [Int.natAbs_pow,Int.natAbs_pow,hz',hp'] at h
    have ht := (Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) (show c<a by omega)).trans_le
      (Nat.pow_le_pow_left (show 2 ≤ p-1 by omega) a)
    omega
  have lower := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr neq))
    (Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp rel))
  have h := lower.trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast,hz',hp'] at h
  suffices hle : 2^c+(p-1)^a < p^a by
    exact lt_of_not_ge (fun he => (not_lt.mpr (Nat.pow_le_pow_right (by omega : 0<p) he))
      (h.trans_lt hle))
  cases a with
  | zero => omega
  | succ a =>
    have hshort : 2^c < p^a :=
      (Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) (show c<a by omega)).trans_le
        (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,pow_succ]
    have hmul := Nat.mul_le_mul_right (p-1) (Nat.pow_le_pow_left (Nat.sub_le p 1) a)
    have hsum := congrArg (fun t => p^a*t) (show p-1+1=p by omega)
    nlinarith only [hmul,hsum,hshort]

lemma bounds {b k e p : ℕ} {z : ℤ} (hp : 3 ≤ p) (hb : 0 < b)
    (hz : z=2 ∨ z= -2) (gap : 2*b < k)
    (rel : (1-(p:ℤ))^(k / b.gcd k) ≡ z^(b / b.gcd k) [ZMOD (p:ℤ)^e])
    (div : (p:ℤ) ∣ z^(b / b.gcd k)-1) :
    e < k / b.gcd k ∧ p ≤ 2^(b / b.gcd k)+1 := by
  let c := b / b.gcd k
  have hg := Nat.gcd_pos_of_pos_left k hb
  have hc : 0 < c := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_left b k)) hg
  have ht : 2*c < k/b.gcd k := by
    by_contra! hn
    have hl := Nat.mul_le_mul_right (b.gcd k) hn
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_right b k),mul_assoc,
      show c*b.gcd k=b from Nat.div_mul_cancel (Nat.gcd_dvd_left b k)] at hl
    omega
  refine ⟨gap_size hp hz hc ht rel,?_⟩
  have hz' : z.natAbs=2 := by rcases hz with rfl|rfl <;> decide
  have hne : z^c ≠ 1 := by
    intro h
    have he := congrArg Int.natAbs h
    rw [Int.natAbs_pow,hz',Int.natAbs_one] at he
    exact ne_of_gt (one_lt_pow₀ (by decide : (1:ℕ)<2) hc.ne') he
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))
    (Int.natAbs_dvd_natAbs.mpr div)
  simpa only [Int.natAbs_natCast,Int.natAbs_pow,Int.natAbs_one,hz'] using
    hh.trans (Int.natAbs_sub_le _ _)

lemma small_length {p b : ℕ} (hb : 3 ≤ b) (hp : p ≤ 2^b+1) :
    (p+1)^2 < 5^b ∧ (p+1)^4 < 24^b := by
  have h8 : 8 ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide : 0<2) hb
  have h4 : 4*(p+1) ≤ 5*2^b := by omega
  have h := Nat.pow_le_pow_left h4 2
  have k := Nat.pow_le_pow_left h4 4
  rw [mul_pow,mul_pow,← pow_mul,mul_comm b 2,pow_mul] at h
  rw [mul_pow,mul_pow,← pow_mul,mul_comm b 4,pow_mul] at k
  have h5 : 25*4^b < 16*5^b := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [pow_add,pow_add]
    have := Nat.pow_le_pow_left (by decide : 4 ≤ 5) t
    have := Nat.one_le_pow t 4 (by decide)
    omega
  have h24 : 625*16^b < 256*24^b := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [pow_add,pow_add]
    have := Nat.pow_le_pow_left (by decide : 16 ≤ 24) t
    have := Nat.one_le_pow t 16 (by decide)
    omega
  norm_num only [Nat.reducePow] at h k
  omega

/-- For p>3 the five-term sum lies strictly between consecutive
squares after scaling by four. -/
lemma five_nonsquare {p y : ℕ} (hp : 5 ≤ p) :
    1+p+p^2+p^3+p^4 ≠ y^2 := by
  intro h
  have h1 : (2*p^2+p)^2 < (2*y)^2 := by nlinarith only [h,hp]
  have h2 : (2*y)^2 < (2*p^2+p+1)^2 := by
    nlinarith only [h,hp, Nat.mul_le_mul_left p hp]
  have := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp h1
  have := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp h2
  omega

lemma no_length_five {p b q : ℕ} (pp : p.Prime) (h5 : 5 ≤ p)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hd : 5 ∣ q-1)
    (ub : (p+1)^4 < 24^b) (eq : σ 1 (p^4) = q^b) : False := by
  have hodd := pp.odd_of_ne_two (by omega)
  rw [sigma_one_apply_prime_pow pp] at eq
  norm_num [sum_range_succ] at eq
  have h24 : q < 24 := by
    by_contra! h
    have ht := ub.trans_le (Nat.pow_le_pow_left h b)
    nlinarith only [ht,eq,Nat.zero_le (p^2),Nat.zero_le (p^3)]
  have hqo := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have heq : q = 11 := by
    have hq21 : q ≠ 21 := by rintro rfl; norm_num at hq
    omega
  subst q
  rcases Nat.even_or_odd b with ⟨t,ht⟩|⟨t,ht⟩
  · rw [ht,pow_add,← sq] at eq
    exact five_nonsquare h5 eq
  · have hl : (1+p+p^2+p^3+p^4)%4 = 1 := by
      have hpm := Nat.odd_iff.mp hodd
      have hm : p%4=1 ∨ p%4=3 := by omega
      rcases hm with hm|hm <;> norm_num [Nat.add_mod,Nat.pow_mod,hm]
    have hr : (11:ℕ)^b%4 = 3 := by
      rw [ht,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
      norm_num
    omega

lemma long_order {p e q b : ℕ} (pp : p.Prime) (h5 : 5 ≤ p)
    (hq : q.Prime) (hq5 : 5 ≤ q) (he : 3 ≤ e+1) (pr : (e+1).Prime)
    (hd : e+1 ∣ q-1) (hb : 3 ≤ b) (hp : p ≤ 2^b+1)
    (eq : σ 1 (p^e) = q^b) : 6 ≤ e ∧ 23 ≤ q := by
  have hd' := pr.odd_of_ne_two (by omega)
  have hodd := Nat.odd_iff.mp hd'
  obtain ⟨ub,ub'⟩ := small_length hb hp
  have h6 : 6 ≤ e := by
    by_contra! hlt
    have h : e=2 ∨ e=4 := by omega
    rcases h with rfl|rfl
    · have ht := ub.trans_le (Nat.pow_le_pow_left hq5 b)
      rw [sigma_one_apply_prime_pow pp] at eq
      norm_num [sum_range_succ] at eq
      nlinarith only [ht,eq]
    · exact no_length_five pp h5 hq hq5 hd ub' eq
  refine ⟨h6,?_⟩
  by_contra! hlt
  have hq' : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 := by
    interval_cases q <;> norm_num at hq <;> norm_num
  have hd'' := Nat.le_of_dvd (by omega : 0 < q-1) hd
  have ub : e ≤ 17 := by omega
  interval_cases e <;> norm_num at pr
  all_goals rcases hq' with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hd

/-- Recover a prime divisor from a list of primes. -/
lemma prime_mem_product {q : ℕ} (hq : q.Prime) (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) (hd : q ∣ ps.prod) : q ∈ ps := by
  obtain ⟨r,hr,hqr⟩ := hq.prime.dvd_prod_iff.mp hd
  rwa [(Nat.prime_dvd_prime_iff_eq hq (hp r hr)).mp hqr]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/reductions/oeis-a144743.R1.H2.R1.lean#L30-L80 (via LTS Wiki)
lemma pratt (p a fuel : ℕ) (ps : List ℕ) (hp : ∀ q ∈ ps, q.Prime)
    (hprod : p-1 = ps.prod) (hsize : p-1 < 2^fuel) :
    let powMod : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun _ prev e =>
      if e = 0 then 1 else
        let t := prev (e/2)
        (t*t * (if e%2 = 0 then 1 else a)) % p)
    (Nat.cast (powMod fuel (p-1)) : ZMod p) = 1 →
    ps.all (fun q => decide ((Nat.cast (powMod fuel ((p-1)/q)) : ZMod p) ≠ 1)) = true →
    p.Prime := by
  intro powMod hpow hsmall
  have cast_powMod (k e : ℕ) (h : e < 2^k) : (Nat.cast (powMod k e) : ZMod p) = (a : ZMod p)^e := by
    induction k generalizing e with
    | zero =>
      have : e = 0 := by simpa using h
      subst e
      simp [powMod]
    | succ k ih =>
      by_cases he : e = 0
      · subst e
        simp [powMod]
      have h' : e/2 < 2^k := by rw [pow_succ] at h; omega
      have hh := ih (e/2) h'
      have hdecomp := Nat.mod_add_div e 2
      change (((if e = 0 then 1 else
        (powMod k (e/2) * powMod k (e/2) * (if e%2 = 0 then 1 else a)) % p : ℕ) : ZMod p)) = _
      rw [if_neg he, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hh, ← pow_add]
      by_cases hbit : e%2 = 0
      · simp only [if_pos hbit, Nat.cast_one, mul_one]
        congr 1
        omega
      · simp only [if_neg hbit, ← pow_succ]
        congr 1
        omega
  rw [cast_powMod _ _ hsize] at hpow
  apply lucas_primality p a hpow
  intro q hq hd
  rw [hprod] at hd
  have hqsmall := of_decide_eq_true (List.all_eq_true.mp hsmall q (prime_mem_product hq ps hp hd))
  rwa [cast_powMod _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hsize)] at hqsmall

/-- A certificate for p lists a Lucas witness and all factors of p−1.
Every cited prime is smaller than p and has its own row. -/
lemma prime_rows (T : List (ℕ × ℕ × List ℕ)) (fuel : ℕ)
    (h : T.all (fun t =>
      let p := t.1
      let a := t.2.1
      let L := t.2.2
      let f : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun _ prev e =>
        if e = 0 then 1 else
          let u := prev (e/2)
          (u*u * (if e%2=0 then 1 else a)) % p)
      decide (p-1=L.prod) && decide (p-1 < 2^fuel) &&
        L.all (fun q => decide (q < p ∧ q ∈ T.map Prod.fst)) &&
        decide ((Nat.cast (f fuel (p-1)) : ZMod p) = 1) &&
        L.all (fun q => decide ((Nat.cast (f fuel ((p-1)/q)) : ZMod p) ≠ 1))) = true) :
    ∀ p ∈ T.map Prod.fst, Nat.Prime p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    obtain ⟨⟨n,a,L⟩,hr,rfl⟩ := List.mem_map.mp hp
    have ok := List.all_eq_true.mp h (n,a,L) hr
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨prod,sz⟩,prev⟩,one⟩,small⟩ := ok
    have prime (q : ℕ) (hq : q ∈ L) : q.Prime := by
      obtain ⟨lt,mem⟩ := of_decide_eq_true (List.all_eq_true.mp prev q hq)
      exact ih q lt mem
    exact pratt n a fuel L prime prod sz one small

set_option maxHeartbeats 800000 in
/-- The product of the primes on this list, to the power 4,
covers every |z^c−1| in the stated range. For each candidate base
above 3 we test the congruence only when p divides that number. -/
lemma small_check :
    ∃ L : List ℕ, (∀ p ∈ L, p.Prime) ∧
      ([2,-2] : List ℤ).all (fun z =>
        (List.range' 3 61).all (fun c =>
          let w := z^c
          let n := (w-1).natAbs
          decide (L.prod^4 % n = 0) &&
            L.all (fun p =>
              if p < 5 ∨ n % p ≠ 0 then true else
                (List.range' (2*c+1) (128-2*c)).all (fun a =>
                  decide ((w-(1-(p:ℤ))^a).natAbs % (p^6) ≠ 0))))) = true := by
  let T : List (ℕ × ℕ × List ℕ) :=
    [(2,1,[]),
    (3,2,[2]),
    (5,2,[2,2]),
    (7,3,[2,3]),
    (11,2,[2,5]),
    (13,2,[2,2,3]),
    (17,3,[2,2,2,2]),
    (19,2,[2,3,3]),
    (23,5,[2,11]),
    (29,2,[2,2,7]),
    (31,3,[2,3,5]),
    (37,2,[2,2,3,3]),
    (41,6,[2,2,2,5]),
    (43,3,[2,3,7]),
    (47,5,[2,23]),
    (53,2,[2,2,13]),
    (59,2,[2,29]),
    (61,2,[2,2,3,5]),
    (67,2,[2,3,11]),
    (71,7,[2,5,7]),
    (73,5,[2,2,2,3,3]),
    (79,3,[2,3,13]),
    (83,2,[2,41]),
    (89,3,[2,2,2,11]),
    (97,5,[2,2,2,2,2,3]),
    (103,5,[2,3,17]),
    (107,2,[2,53]),
    (109,6,[2,2,3,3,3]),
    (113,3,[2,2,2,2,7]),
    (127,3,[2,3,3,7]),
    (131,2,[2,5,13]),
    (137,3,[2,2,2,17]),
    (151,6,[2,3,5,5]),
    (157,5,[2,2,3,13]),
    (163,2,[2,3,3,3,3]),
    (167,5,[2,83]),
    (173,2,[2,2,43]),
    (179,2,[2,89]),
    (197,2,[2,2,7,7]),
    (223,3,[2,3,37]),
    (233,3,[2,2,2,29]),
    (241,7,[2,2,2,2,3,5]),
    (251,6,[2,5,5,5]),
    (257,3,[2,2,2,2,2,2,2,2]),
    (281,3,[2,2,2,5,7]),
    (283,3,[2,3,47]),
    (293,2,[2,2,73]),
    (307,5,[2,3,3,17]),
    (331,3,[2,3,5,11]),
    (337,10,[2,2,2,2,3,7]),
    (389,2,[2,2,97]),
    (397,5,[2,2,3,3,11]),
    (421,2,[2,2,3,5,7]),
    (431,7,[2,5,43]),
    (439,15,[2,3,73]),
    (509,2,[2,2,127]),
    (569,3,[2,2,2,71]),
    (571,3,[2,3,5,19]),
    (601,7,[2,2,2,3,5,5]),
    (617,3,[2,2,2,7,11]),
    (631,3,[2,3,3,5,7]),
    (653,2,[2,2,163]),
    (673,5,[2,2,2,2,2,3,7]),
    (683,5,[2,11,31]),
    (733,6,[2,2,3,61]),
    (881,3,[2,2,2,2,5,11]),
    (1039,3,[2,3,173]),
    (1097,3,[2,2,2,137]),
    (1103,5,[2,19,29]),
    (1123,2,[2,3,11,17]),
    (1231,3,[2,3,5,41]),
    (1289,6,[2,2,2,7,23]),
    (1321,13,[2,2,2,3,5,11]),
    (1613,3,[2,2,13,31]),
    (1777,5,[2,2,2,2,3,37]),
    (1801,11,[2,2,2,3,3,5,5]),
    (2089,7,[2,2,2,3,3,29]),
    (2113,5,[2,2,2,2,2,2,3,11]),
    (2143,3,[2,3,3,7,17]),
    (2179,7,[2,3,3,11,11]),
    (2351,13,[2,5,5,47]),
    (2713,5,[2,2,2,3,113]),
    (2731,3,[2,3,5,7,13]),
    (2833,5,[2,2,2,2,3,59]),
    (2857,11,[2,2,2,3,7,17]),
    (2887,5,[2,3,13,37]),
    (2971,10,[2,3,3,3,5,11]),
    (3191,11,[2,5,11,29]),
    (4051,10,[2,3,3,3,3,5,5]),
    (4513,7,[2,2,2,2,2,3,47]),
    (5419,3,[2,3,3,7,43]),
    (6361,19,[2,2,2,3,5,53]),
    (6529,7,[2,2,2,2,2,2,2,3,17]),
    (7331,2,[2,5,733]),
    (8191,17,[2,3,3,5,7,13]),
    (8501,7,[2,2,5,5,5,17]),
    (9719,17,[2,43,113]),
    (10639,6,[2,3,3,3,197]),
    (11119,3,[2,3,17,109]),
    (13367,5,[2,41,163]),
    (15271,11,[2,3,5,509]),
    (19333,2,[2,2,3,3,3,179]),
    (20857,10,[2,2,2,3,11,79]),
    (20897,3,[2,2,2,2,2,653]),
    (23311,3,[2,3,3,5,7,37]),
    (32377,5,[2,2,2,3,19,71]),
    (37171,3,[2,3,3,5,7,59]),
    (43691,6,[2,5,17,257]),
    (43987,2,[2,3,7331]),
    (61681,29,[2,2,2,2,3,5,257]),
    (65537,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]),
    (69431,13,[2,5,53,131]),
    (86171,7,[2,5,7,1231]),
    (87211,13,[2,3,3,3,5,17,19]),
    (92737,5,[2,2,2,2,2,2,3,3,7,23]),
    (116131,2,[2,3,5,7,7,79]),
    (121369,7,[2,2,2,3,13,389]),
    (122921,3,[2,2,2,5,7,439]),
    (131071,3,[2,3,5,17,257]),
    (174763,17,[2,3,3,7,19,73]),
    (175949,2,[2,2,43987]),
    (178481,3,[2,2,2,2,5,23,97]),
    (179951,7,[2,5,5,59,61]),
    (201961,13,[2,2,2,3,3,3,5,11,17]),
    (262657,5,[2,2,2,2,2,2,2,2,2,3,3,3,19]),
    (524287,3,[2,3,3,3,7,19,73]),
    (599479,6,[2,3,11,31,293]),
    (649657,5,[2,2,2,3,3,7,1289]),
    (699053,2,[2,2,174763]),
    (1212847,5,[2,3,19,10639]),
    (2099863,3,[2,3,3,43,2713]),
    (2796203,5,[2,23,89,683]),
    (2991673,7,[2,2,2,3,3,37,1123]),
    (3033169,7,[2,2,2,2,3,29,2179]),
    (8060489,3,[2,2,2,23,71,617]),
    (13264529,3,[2,2,2,2,31,47,569]),
    (15790321,19,[2,2,2,2,3,3,5,7,13,241]),
    (18837001,19,[2,2,2,3,3,5,5,5,7,13,23]),
    (20394401,3,[2,2,2,2,2,5,5,13,37,53]),
    (22366891,3,[2,3,3,5,7,13,2731]),
    (25781083,5,[2,3,37,116131]),
    (48912491,10,[2,5,11,23,19333]),
    (67254877,2,[2,2,3,3,13,131,1097]),
    (160465489,17,[2,2,2,2,3,19,175949]),
    (164511353,3,[2,2,2,41,59,8501]),
    (616318177,5,[2,2,2,2,2,3,37,167,1039]),
    (715827883,5,[2,3,7,11,31,151,331]),
    (1824726041,3,[2,2,2,5,37,59,20897]),
    (2147483647,7,[2,3,3,7,11,31,151,331]),
    (8831418697,15,[2,2,2,3,3,41,2991673]),
    (77158673929,11,[2,2,2,3,3,3,7,73,699053]),
    (165768537521,3,[2,2,2,2,5,47,2887,15271]),
    (2932031007403,3,[2,3,7,7,43,127,337,5419]),
    (3203431780337,3,[2,2,2,2,59,421,8060489]),
    (4363953127297,5,[2,2,2,2,2,2,2,3,7,7,127,337,5419]),
    (4432676798593,5,[2,2,2,2,2,2,2,3,3,7,7,43,337,5419]),
    (28059810762433,5,[2,2,2,2,2,2,3,41,53,67254877]),
    (768614336404564651,3,[2,3,5,5,7,11,13,31,41,61,151,331,1321]),
    (2305843009213693951,37,[2,3,3,5,5,7,11,13,31,41,61,151,331,1321])]
  refine ⟨T.map Prod.fst,prime_rows T 64 ?_,?_⟩
  · decide +kernel
  · decide +kernel

lemma compact_check {p a c e : ℕ} {z : ℤ} (pp : p.Prime)
    (h5 : 5 ≤ p) (hz : z=2 ∨ z= -2) (hc : 3 ≤ c) (ha : 2*c<a) (he : 6 ≤ e)
    (hd : (p:ℤ) ∣ z^c-1) (rel : (1-(p:ℤ))^a ≡ z^c [ZMOD (p:ℤ)^e]) :
    129 ≤ a := by
  by_contra! hlt
  obtain ⟨L,primes,ok⟩ := small_check
  have hc' : c ∈ List.range' 3 61 :=
    List.mem_range'.mpr ⟨c-3,by omega,by omega⟩
  have ha' : a ∈ List.range' (2*c+1) (128-2*c) :=
    List.mem_range'.mpr ⟨a-(2*c+1),by omega,by omega⟩
  have hl := List.all_eq_true.mp ok z (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hz)
  have step := List.all_eq_true.mp hl c hc'
  have ⟨cover,check⟩ := Bool.and_eq_true _ _ |>.mp step
  have hd' : p ∣ (z^c-1).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  have hx : p ∣ L.prod^4 :=
    hd'.trans (Nat.dvd_iff_mod_eq_zero.mpr (of_decide_eq_true cover))
  have hm := prime_mem_product pp L primes (pp.dvd_of_dvd_pow hx)
  have hq := List.all_eq_true.mp check p hm
  have hmod := Nat.dvd_iff_mod_eq_zero.mp hd'
  simp only [if_neg (show ¬ (p < 5 ∨ (z^c-1).natAbs % p ≠ 0) by omega)] at hq
  have hn := of_decide_eq_true (List.all_eq_true.mp hq a ha')
  apply hn
  apply Nat.dvd_iff_mod_eq_zero.mp
  have hd6 := Int.natAbs_dvd_natAbs.mpr
    (Int.modEq_iff_dvd.mp (rel.of_dvd (pow_dvd_pow (p:ℤ) he)))
  simpa only [Int.natAbs_pow, Int.natAbs_natCast] using hd6

/-- Consolidate the restrictions on a prime greater than 3. -/
lemma large_data {m p q k b : ℕ} {z : ℤ} (hm : Odd m) (hq : q.Prime) (ho : Odd q)
    (hk : 2 ≤ k) (hp : p ∈ m.primeFactors) (h5 : 5 ≤ p)
    (eq : σ 1 (p ^ m.factorization p) = q ^ b)
    (side : m+1 = 2*q^k ∨ m = 2*q^k+1) (hz : z=2 ∨ z= -2)
    (hs : z * (q:ℤ)^k ≡ 1 [ZMOD (m:ℤ)]) :
    23 ≤ q ∧ 129 ≤ k / b.gcd k ∧
    (let e := m.factorization p
     let g := b.gcd k
     p.Prime ∧ 5 ≤ p ∧ 3 ≤ b / g ∧ 2*b < k ∧
     6 ≤ e ∧ e < k / g ∧ (e+1).Prime ∧ e+1 ∣ q-1 ∧
     e+1 = orderOf (p : ZMod q) ∧ (∑ i ∈ range (e+1), p^i) = q^b ∧
     p ≤ 2^(b / g)+1 ∧ (p : ℤ) ∣ z^(b / g)-1 ∧
     (1-(p : ℤ))^(k / g) ≡ z^(b / g) [ZMOD (p : ℤ)^e]) := by
  have pp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨hb,he,pr,ord,dv,q5⟩ := shape hm hq ho hp eq
  obtain ⟨rel,div⟩ := link hp eq hs
  have gap := exponent_gap hm hq ho hk hp eq side hz hs
  obtain ⟨hle,hp2⟩ := bounds (by omega) hb hz gap rel div
  have lo := at_least_three h5 hb hz div
  have le := Nat.div_le_self b (b.gcd k)
  have hpb := hp2.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<2) le) 1)
  obtain ⟨e6,q23⟩ := long_order pp h5 hq q5 he pr dv (by omega) hpb eq
  have lt : 2*(b / b.gcd k) < k / b.gcd k := by
    by_contra! h
    have hh := Nat.mul_le_mul_right (b.gcd k) h
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_right b k),mul_assoc,
      Nat.div_mul_cancel (Nat.gcd_dvd_left b k)] at hh
    omega
  have hk' := compact_check pp h5 hz lo lt e6 div rel
  rw [sigma_one_apply_prime_pow pp] at eq
  exact ⟨q23,hk',pp,h5,lo,gap,e6,hle,pr,dv,ord,eq,hp2,div,rel⟩

lemma three_data {m q k d : ℕ} {z : ℤ} (hm : Odd m) (hq : q.Prime) (ho : Odd q)
    (hk : 2 ≤ k) (hp : 3 ∈ m.primeFactors)
    (eq : σ 1 (3 ^ m.factorization 3) = q ^ d)
    (side : m+1 = 2*q^k ∨ m = 2*q^k+1) (hz : z=2 ∨ z= -2)
    (hs : z * (q:ℤ)^k ≡ 1 [ZMOD (m:ℤ)]) :
    (let e := m.factorization 3
     let g := d.gcd k
     0 < d ∧ 2*d < k ∧
     2 ≤ e ∧ e < k / g ∧ (e+1).Prime ∧ e+1 ∣ q-1 ∧
     e+1 = orderOf (3 : ZMod q) ∧ (∑ i ∈ range (e+1), (3:ℕ)^i) = q^d ∧
     3 ≤ 2^(d / g)+1 ∧ (3 : ℤ) ∣ z^(d / g)-1 ∧
     (1-(3 : ℤ))^(k / g) ≡ z^(d / g) [ZMOD (3 : ℤ)^e]) := by
  obtain ⟨hb,he,pr,ord,dv,-⟩ := shape hm hq ho hp eq
  obtain ⟨rel,div⟩ := link hp eq hs
  have gap := exponent_gap hm hq ho hk hp eq side hz hs
  obtain ⟨hle,hp2⟩ := bounds le_rfl hb hz gap rel div
  rw [sigma_one_apply_prime_pow Nat.prime_three] at eq
  exact ⟨hb,gap,by omega,hle,pr,dv,ord,eq,hp2,div,rel⟩

/-- Exclude simultaneous prime-power geometric sums in bases 3 and p ≥ 5. -/
def H1 : Prop :=
  ∀ (q k m : ℕ) (z : ℤ), q.Prime → 23 ≤ q → 129 ≤ k →
    ((m+1 = 2*q^k ∧ z=2) ∨ (m = 2*q^k+1 ∧ z= -2)) →
    q^k ∣ σ 1 m → ∀ p b d : ℕ, 129 ≤ k / b.gcd k →
    (let e := m.factorization p
     let g := b.gcd k
     p.Prime ∧ 5 ≤ p ∧ 3 ≤ b / g ∧ 2*b < k ∧
     6 ≤ e ∧ e < k / g ∧ (e+1).Prime ∧ e+1 ∣ q-1 ∧
     e+1 = orderOf (p : ZMod q) ∧ (∑ i ∈ range (e+1), p^i) = q^b ∧
     p ≤ 2^(b / g)+1 ∧ (p : ℤ) ∣ z^(b / g)-1 ∧
     (1-(p : ℤ))^(k / g) ≡ z^(b / g) [ZMOD (p : ℤ)^e]) →
    (let e := m.factorization 3
     let g := d.gcd k
     0 < d ∧ 2*d < k ∧
     2 ≤ e ∧ e < k / g ∧ (e+1).Prime ∧ e+1 ∣ q-1 ∧
     e+1 = orderOf (3 : ZMod q) ∧ (∑ i ∈ range (e+1), (3:ℕ)^i) = q^d ∧
     3 ≤ 2^(d / g)+1 ∧ (3 : ℤ) ∣ z^(d / g)-1 ∧
     (1-(3 : ℤ))^(k / g) ≡ z^(d / g) [ZMOD (3 : ℤ)^e]) → False

/-- Exclude two distinct bases greater than 3 on the same neighbor. -/
def H2 : Prop :=
  ∀ (q k m : ℕ) (z : ℤ), q.Prime → 23 ≤ q → 129 ≤ k →
    ((m+1 = 2*q^k ∧ z=2) ∨ (m = 2*q^k+1 ∧ z= -2)) →
    q^k ∣ σ 1 m → ∀ p r b d : ℕ, r ≠ p → 129 ≤ k / b.gcd k → 129 ≤ k / d.gcd k →
    (let e := m.factorization p
     let g := b.gcd k
     p.Prime ∧ 5 ≤ p ∧ 3 ≤ b / g ∧ 2*b < k ∧
     6 ≤ e ∧ e < k / g ∧ (e+1).Prime ∧ e+1 ∣ q-1 ∧
     e+1 = orderOf (p : ZMod q) ∧ (∑ i ∈ range (e+1), p^i) = q^b ∧
     p ≤ 2^(b / g)+1 ∧ (p : ℤ) ∣ z^(b / g)-1 ∧
     (1-(p : ℤ))^(k / g) ≡ z^(b / g) [ZMOD (p : ℤ)^e]) →
    (let e := m.factorization r
     let g := d.gcd k
     r.Prime ∧ 5 ≤ r ∧ 3 ≤ d / g ∧ 2*d < k ∧
     6 ≤ e ∧ e < k / g ∧ (e+1).Prime ∧ e+1 ∣ q-1 ∧
     e+1 = orderOf (r : ZMod q) ∧ (∑ i ∈ range (e+1), r^i) = q^d ∧
     r ≤ 2^(d / g)+1 ∧ (r : ℤ) ∣ z^(d / g)-1 ∧
     (1-(r : ℤ))^(k / g) ≡ z^(d / g) [ZMOD (r : ℤ)^e]) → False

lemma high_impossible (h₁ : H1) (h₂ : H2) {q k m : ℕ} {z : ℤ}
    (hq : q.Prime) (ho : Odd q) (hk : 2 ≤ k)
    (sign : (m+1 = 2*q^k ∧ z=2) ∨ (m = 2*q^k+1 ∧ z= -2))
    (hc : ¬m.Prime) (hd : q^k ∣ σ 1 m) : False := by
  have side : m+1 = 2*q^k ∨ m = 2*q^k+1 := sign.imp And.left And.left
  have hz : z=2 ∨ z= -2 := sign.imp And.right And.right
  have hm := Nat.odd_iff.mpr (show m%2=1 by omega)
  have hs : z * (q:ℤ)^k ≡ 1 [ZMOD (m:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    rcases sign with ⟨h,rfl⟩|⟨h,rfl⟩
    · refine ⟨-1,?_⟩
      zify at h
      linarith only [h]
    · refine ⟨1,?_⟩
      zify at h
      linarith only [h]
  obtain ⟨p,hp,ep⟩ := pure hm hq ho hk side hc hd
  obtain ⟨q23,lb,dp⟩ := large_data hm hq ho hk (mem_of_mem_erase hp)
    (at_least_five hm hp).2 ep side hz hs
  have kBound := lb.trans (Nat.div_le_self _ _)
  obtain ⟨r,hr,ne,er⟩ := second hm hq ho hk side hc hd hp ep
  by_cases r3 : r=3
  · subst r
    exact h₁ q k m z hq q23 kBound sign hd p _ _ lb dp (three_data hm hq ho hk hr er side hz hs)
  · have r5 := (at_least_five hm (mem_erase.mpr ⟨r3,hr⟩)).2
    obtain ⟨-,lb',dr⟩ := large_data hm hq ho hk hr r5 er side hz hs
    exact h₂ q k m z hq q23 kBound sign hd p r _ _ ne lb lb' dp dr

lemma upper_not_prime {q k : ℕ} (hq : q.Prime) (ho : Odd q) (hk : 2 ≤ k)
    (hd : q^k ∣ σ 1 (2*q^k+1)) : ¬(2*q^k+1).Prime := by
  intro hp
  have eq : σ 1 (2*q^k+1) = (2*q^k+1)+1 := by
    simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) hp
  rw [eq,add_assoc] at hd
  have h2 : q^k ∣ 2 := (Nat.dvd_add_right (dvd_mul_left _ 2)).mp hd
  exact ho.not_two_dvd_nat (by
    have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((dvd_pow_self q (by omega : k≠0)).trans h2)
    rw [he])

theorem main : H1 → H2 → OMA.R_mo_461219_R2_H1_R1.H1 := by
  intro h₁ h₂ q k hq ne hk
  dsimp only
  intro hval _
  have ho := hq.odd_of_ne_two ne
  have hx := Nat.one_le_pow k q hq.pos
  by_contra hc
  by_cases hl : k ≤ (σ 1 (2*q^k-1)).factorization q
  · have hd := (hq.pow_dvd_iff_le_factorization
      (sigma_pos_iff.mpr (by omega : 0 < 2*q^k-1) : 0 < σ 1 (2*q^k-1)).ne').mpr hl
    exact high_impossible h₁ h₂ (z:=2) hq ho hk (.inl ⟨by omega,rfl⟩) hc hd
  · have hu : k ≤ (σ 1 (2*q^k+1)).factorization q := by
      omega
    have hd := (hq.pow_dvd_iff_le_factorization
      (sigma_pos_iff.mpr (by omega : 0 < 2*q^k+1) : 0 < σ 1 (2*q^k+1)).ne').mpr hu
    exact high_impossible h₁ h₂ (z:=-2) hq ho hk (.inr ⟨rfl,rfl⟩)
      (upper_not_prime hq ho hk hd) hd

end OMA.R_mo_461219_R2_H1_R1_H1_R1
