import OMAReductions.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1

/-!
If a prime square divides the nth Euclid number with cofactor m, the
two odd squares bracketing 2m give large prime divisors of both gaps.
This excludes a range of large square divisors and forces three primes
in the remaining small-cofactor case.
-/

-- Reduction EuclidNumbers.euclid_numbers_are_square_free.R1.H2.R1.H2.R1 of step EuclidNumbers.euclid_numbers_are_square_free.R1.H2.R1.H2
-- Credit: @winsid96

namespace OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5fecc7c286ef260e0717edc650216d195be2e1da/proofs/EuclidNumbers.euclid_numbers_are_square_free.R1.H1.lean#L6-L16 (via LTS Wiki)
private theorem prefix_div {n p : ℕ} (hp : p.Prime) (hlt : p < Nat.nth Nat.Prime n) :
    p ∣ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i := by
  have hi : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have hin : Nat.count Nat.Prime p < n := by
    rw [← hi] at hlt
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).1 hlt
  have h := Finset.dvd_prod_of_mem (fun i => i.nth Nat.Prime) (Finset.mem_range.2 hin)
  rwa [hi] at h

private theorem odd_sq {a : ℕ} (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have h : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rcases h with h | h | h | h <;> rw [h]

private theorem euclid_mod_four (n : ℕ) (hn : 0 < n) :
    (1 + ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) % 4 = 3 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.prod_range_succ]
    by_cases h : n = 0
    · subst n
      simp [Nat.nth_prime_zero_eq_two]
    have hi := ih (by omega)
    have hp := Nat.prime_nth_prime n
    have hodd := hp.mod_two_eq_one_iff_ne_two.mpr
      (show Nat.nth Nat.Prime n ≠ 2 by have := Nat.add_two_le_nth_prime n; omega)
    have he : Nat.nth Nat.Prime n % 4 = 1 ∨ Nat.nth Nat.Prime n % 4 = 3 := by omega
    have ht : (∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) % 4 = 2 := by omega
    rw [Nat.add_mod, Nat.mul_mod, ht]
    rcases he with he | he <;> rw [he]

-- Products of odd primes congruent to ±1 remain congruent to ±1.
private theorem good_product (r : ℕ) (hr : r % 2 = 1)
    (h : ∀ p : ℕ, p.Prime → p ∣ r → p % 8 = 1 ∨ p % 8 = 7) :
    r % 8 = 1 ∨ r % 8 = 7 := by
  induction r using induction_on_primes with
  | zero => omega
  | one => decide
  | prime_mul p a hp ih =>
    have ha : a % 2 = 1 := by
      by_contra h'
      have hz : a % 2 = 0 := by omega
      rw [Nat.mul_mod, hz, mul_zero] at hr
      contradiction
    have hu := h p hp (dvd_mul_right _ _)
    have hv := ih ha (fun q hq hd => h q hq (hd.trans (dvd_mul_left _ _)))
    rw [Nat.mul_mod]
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] <;> decide

-- For a small odd prime dividing the discrepancy, (aq)² = 2 mod p.
private theorem gap_residue {n q m a r p : ℕ}
    (he : 1 + ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i = q^2*m)
    (hgap : a^2 + r = 2*m ∨ 2*m + r = a^2)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ r) (hlt : p < Nat.nth Nat.Prime n) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hr : (r : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff r p).mpr hd
  have hsq : (a : ZMod p)^2 = 2*m := by
    rcases hgap with h | h
    · have h' := congrArg (Nat.cast : ℕ → ZMod p) h
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, hr, add_zero] using h'
    · have h' := congrArg (Nat.cast : ℕ → ZMod p) h.symm
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, hr, add_zero] using h'
  have ht : ((∏ i ∈ Finset.range n, Nat.nth Nat.Prime i : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (prefix_div hp hlt)
  have hm : (q : ZMod p)^2 * m = 1 := by
    have hh := congrArg (Nat.cast : ℕ → ZMod p) he.symm
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, ht, add_zero] using hh
  apply (ZMod.exists_sq_eq_two_iff hp2).mp
  refine ⟨(a : ZMod p) * q, ?_⟩
  rw [← pow_two, mul_pow, hsq]
  calc
    (2 : ZMod p) = 2 * ((q : ZMod p)^2 * m) := by rw [hm, mul_one]
    _ = _ := by ring

private theorem gap_size {n q m a r : ℕ} (hn : 6 ≤ n)
    (he : 1 + ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i = q^2*m)
    (hgap : a^2 + r = 2*m ∨ 2*m + r = a^2)
    (hr : r % 8 = 3 ∨ r % 8 = 5) :
    Nat.nth Nat.Prime n ≤ r ∧ (r.Prime ∨ 7 * Nat.nth Nat.Prime n ≤ r) := by
  classical
  have hbad : ¬ ∀ p : ℕ, p.Prime → p ∣ r → p % 8 = 1 ∨ p % 8 = 7 := by
    intro h
    have hu := good_product r (by omega) h
    omega
  push Not at hbad
  obtain ⟨p, hp, hd, h1, h7⟩ := hbad
  have hbound : Nat.nth Nat.Prime n ≤ p := by
    by_contra! h
    have hp2 : p ≠ 2 := by intro e; subst p; omega
    exact (gap_residue he hgap hp hp2 hd h).elim h1 h7
  refine ⟨hbound.trans (Nat.le_of_dvd (by omega) hd), ?_⟩
  obtain ⟨c, hc⟩ := hd
  by_cases h : c = 1
  · exact Or.inl (by simpa [hc, h] using hp)
  have hodd : c % 2 = 1 := by
    by_contra h'
    have heven : 2 ∣ r := (show 2 ∣ c by omega).trans ⟨p, by rw [hc, Nat.mul_comm]⟩
    omega
  have hsmall : 7 ≤ c := by
    by_contra! ht
    have hc' : c.Prime := by
      rcases (show c = 3 ∨ c = 5 by omega) with e | e <;> rw [e] <;> decide
    have hl := Nat.add_two_le_nth_prime n
    have hd' : c ∣ r := ⟨p, by rw [hc, Nat.mul_comm]⟩
    have := gap_residue he hgap hc' (by omega) hd' (by omega)
    omega
  exact Or.inr (by rw [hc, Nat.mul_comm p]; exact Nat.mul_le_mul hsmall hbound)

private theorem brackets {m : ℕ} (hm : m % 4 = 3) :
    ∃ a l u : ℕ, a % 2 = 1 ∧ a^2 + l = 2*m ∧ 2*m + u = (a+2)^2 ∧
      l % 8 = 5 ∧ u % 8 = 3 := by
  let x := Nat.sqrt (2*m)
  have hx : x^2 ≤ 2*m := Nat.sqrt_le' _
  have hx' : 2*m < (x+1)^2 := Nat.lt_succ_sqrt' _
  have hpos : 0 < x := by
    by_contra! h
    rw [show x = 0 by omega] at hx'
    norm_num at hx'
    omega
  let a := if x % 2 = 1 then x else x-1
  have ha : a % 2 = 1 ∧ a ≤ x ∧ x+1 ≤ a+2 := by
    unfold a
    split <;> omega
  have hlo := (Nat.pow_le_pow_left ha.2.1 2).trans hx
  have hhi := hx'.trans_le (Nat.pow_le_pow_left ha.2.2 2)
  have h1 := odd_sq ha.1
  have h2 := odd_sq (a := a+2) (by omega)
  exact ⟨a, 2*m-a^2, (a+2)^2-2*m, ha.1, by omega, by omega, by omega, by omega⟩

private theorem cofactor_prime {n q m : ℕ} (hm : m % 4 = 3)
    (he : 1 + ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i = q^2*m)
    (hs : m < (Nat.nth Nat.Prime n)^2) : m.Prime := by
  by_contra hc
  have hmin := Nat.minFac_prime (show m ≠ 1 by omega)
  have hlt : m.minFac < Nat.nth Nat.Prime n := by
    by_contra! h
    exact hs.not_ge ((Nat.pow_le_pow_left h 2).trans (Nat.minFac_sq_le_self (by omega) hc))
  have hdiv : m.minFac ∣ q^2*m := (Nat.minFac_dvd m).trans (dvd_mul_left _ _)
  rw [← he] at hdiv
  exact hmin.not_dvd_one ((Nat.dvd_add_left (prefix_div hmin hlt)).mp hdiv)

private theorem gap_arithmetic {a l u p m : ℕ} (hp : 2 ≤ p) (h₁ : a^2 + l = 2*m)
    (h₂ : 2*m + u = (a+2)^2) (hl : p ≤ l) (hu : p ≤ u) :
    p^2 + 4 ≤ 8*m ∧ (m < p^2 → l < 7*p ∧ u < 7*p) := by
  have hsum : l + u = 4*a + 4 := by nlinarith only [h₁, h₂]
  constructor
  · have hsq := Nat.pow_le_pow_left (show p-2 ≤ 2*a by omega) 2
    have he : (p-2+2)^2 = p^2 := by rw [show p-2+2 = p by omega]
    nlinarith only [hsq, he, h₁, hl, show p-2+2 = p by omega]
  · intro hsmall
    have ht : a+1 < 2*p := by
      by_contra! h
      have hw := Nat.pow_le_pow_left h 2
      have hd := two_mul_le_add_sq a 1
      nlinarith only [hw, hd, hsmall, h₁, hl, hp]
    omega

theorem cofactor_bound {n q m : ℕ} (hn : 6 ≤ n) (hq : q.Prime)
    (hqn : Nat.nth Nat.Prime n ≤ q)
    (he : 1 + ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i = q^2*m) :
    (Nat.nth Nat.Prime n)^2 + 4 ≤ 8*m ∧
    (m < (Nat.nth Nat.Prime n)^2 →
      m.Prime ∧ m % 4 = 3 ∧ ∃ a l u : ℕ, a % 2 = 1 ∧ a^2 + l = 2*m ∧
        2*m + u = (a+2)^2 ∧ l.Prime ∧ u.Prime ∧
        Nat.nth Nat.Prime n ≤ l ∧ Nat.nth Nat.Prime n ≤ u) := by
  have hp := Nat.add_two_le_nth_prime n
  have hqodd := hq.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hqs := odd_sq hqodd
  have hm : m % 4 = 3 := by
    have ht := euclid_mod_four n (by omega)
    rw [he, Nat.mul_mod, show q^2 % 4 = 1 by omega, one_mul, Nat.mod_mod] at ht
    exact ht
  obtain ⟨a, l, u, ha, hl, hu, hl5, hu3⟩ := brackets hm
  obtain ⟨hlp, hl'⟩ := gap_size hn he (Or.inl hl) (Or.inr hl5)
  obtain ⟨hup, hu'⟩ := gap_size hn he (Or.inr hu) (Or.inl hu3)
  obtain ⟨hbound, hsmall⟩ := gap_arithmetic (by omega) hl hu hlp hup
  refine ⟨hbound, fun hs => ⟨cofactor_prime hm he hs, hm, a, l, u, ha, hl, hu,
    hl'.resolve_right (hsmall hs).1.not_ge, hu'.resolve_right (hsmall hs).2.not_ge, hlp, hup⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52405a78d7cd85cbef6b4d33687008fe5301ec9f/reductions/oeis-a007675.R1.H2.R1.lean#L108-L111 (via LTS Wiki)
private lemma multiply_lifts (q a b : ℕ) :
    (1 + q*a)*(1 + q*b) ≡ 1 + q*(a+b) [MOD q*q] := by
  rw [show (1 + q*a)*(1 + q*b) = (1 + q*(a+b))+(q*q)*(a*b) by ring]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52405a78d7cd85cbef6b4d33687008fe5301ec9f/reductions/oeis-a007675.R1.H2.R1.lean#L121-L130 (via LTS Wiki)
-- Adapted to an indexed product.
private lemma product_lift {s : Finset ℕ} {q n : ℕ} {f g : ℕ → ℕ}
    (h : ∀ x ∈ s, g x ^ n = 1 + q * f x) :
    (∏ x ∈ s, g x) ^ n ≡ 1 + q * ∑ x ∈ s, f x [MOD q*q] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, mul_pow, Finset.sum_insert hx, h x (Finset.mem_insert_self ..)]
    exact ((ih fun y hy => h y (Finset.mem_insert_of_mem hy)).mul_left _).trans
      (multiply_lifts _ _ _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52405a78d7cd85cbef6b4d33687008fe5301ec9f/reductions/oeis-a007675.R1.H2.R1.lean#L133-L168 (via LTS Wiki)
-- Only the zero-digit implication is needed for the smaller primes.
private theorem quotient_sum {q n : ℕ} (hq : q.Prime) (hodd : 2 < q)
    (hqn : Nat.nth Nat.Prime n ≤ q)
    (h : (∏ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ZMod (q ^ 2))) = -1) :
    q ∣ ∑ i ∈ Finset.range n, ((Nat.nth Nat.Prime i) ^ (q-1) - 1) / q := by
  let f := fun i => ((Nat.nth Nat.Prime i) ^ (q-1) - 1) / q
  have hf (i : ℕ) (hi : i ∈ Finset.range n) :
      (Nat.nth Nat.Prime i) ^ (q-1) = 1 + q * f i := by
    have hlt := ((Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr
      (Finset.mem_range.mp hi)).trans_le hqn
    have hp := Nat.prime_nth_prime i
    have hc := (Nat.coprime_primes hp hq).2 hlt.ne
    have hpos : 0 < (Nat.nth Nat.Prime i) ^ (q-1) := pow_pos hp.pos _
    have hd := (Nat.modEq_iff_dvd' (by omega : 1 ≤ (Nat.nth Nat.Prime i) ^ (q-1))).mp
      (Nat.ModEq.pow_card_sub_one_eq_one hq hc).symm
    have := Nat.mul_div_cancel' hd
    unfold f
    omega
  have hl := product_lift (g := Nat.nth Nat.Prime) (q := q) (n := q-1) hf
  have hev : Even (q-1) := Nat.Odd.sub_odd (hq.odd_of_ne_two (by omega)) odd_one
  have hu : (∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) ^ (q-1) ≡ 1 [MOD q*q] := by
    rw [← pow_two]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow, Nat.cast_prod, h, hev.neg_pow, one_pow, Nat.cast_one]
  have hv : 1 + q * ∑ i ∈ Finset.range n, f i ≡ 1 + q * 0 [MOD q*q] := by
    simpa only [mul_zero, add_zero] using hl.symm.trans hu
  exact Nat.modEq_zero_iff_dvd.mp
    (Nat.ModEq.mul_left_cancel' hq.ne_zero (Nat.ModEq.add_left_cancel' 1 hv))

-- Between the quadratic cutoff and the square of the next prime,
-- a cofactor must be prime with two prime gaps to odd squares.
def H1 : Prop :=
  ∀ n m : ℕ, 6 ≤ n → m.Prime → m % 4 = 3 →
    (Nat.nth Nat.Prime n)^2 + 4 ≤ 8*m → m < (Nat.nth Nat.Prime n)^2 →
    (∃ a l u : ℕ, a % 2 = 1 ∧ a^2 + l = 2*m ∧ 2*m + u = (a+2)^2 ∧
      l.Prime ∧ u.Prime ∧ Nat.nth Nat.Prime n ≤ l ∧ Nat.nth Nat.Prime n ≤ u) →
    m ∣ EuclidNumbers.Euclid n → m < EuclidNumbers.Euclid n →
    ¬ IsSquare (EuclidNumbers.Euclid n / m)

-- In the complementary range test cancellation of Fermat quotients
-- at first-order prime divisors using arithmetic modulo q.
def H2 : Prop :=
  ∀ n q : ℕ, 6 ≤ n → q.Prime → Nat.nth Nat.Prime n ≤ q →
    q^2 * (Nat.nth Nat.Prime n)^2 ≤ EuclidNumbers.Euclid n →
    q ∣ EuclidNumbers.Euclid n →
    ¬ q ∣ ∑ i ∈ Finset.range n, ((Nat.nth Nat.Prime i) ^ (q-1) - 1) / q

theorem main : H1 → H2 →
    OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1.H2 := by
  intro hs hl n q hn hq hqn _ h
  have hd : q^2 ∣ EuclidNumbers.Euclid n := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    unfold EuclidNumbers.Euclid
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_prod, h, add_neg_cancel]
  obtain ⟨m, he⟩ := hd
  have hp := Nat.add_two_le_nth_prime n
  obtain ⟨hb, hcase⟩ := cofactor_bound (m := m) hn hq hqn he
  rcases lt_or_ge m ((Nat.nth Nat.Prime n)^2) with hsmall | hlarge
  · obtain ⟨hm, hr, hg⟩ := hcase hsmall
    have hdiv : m ∣ EuclidNumbers.Euclid n := by rw [he]; exact dvd_mul_left _ _
    have hlt : m < EuclidNumbers.Euclid n := by
      rw [he]
      have hq2 : 1 < q^2 := one_lt_pow₀ hq.one_lt (by decide)
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hq2 hm.pos
    apply hs n m hn hm hr hb hsmall hg hdiv hlt
    refine ⟨q, ?_⟩
    rw [he, Nat.mul_div_cancel _ hm.pos, pow_two]
  · have hql : q^2 * (Nat.nth Nat.Prime n)^2 ≤ EuclidNumbers.Euclid n :=
      (Nat.mul_le_mul_left _ hlarge).trans_eq he.symm
    have hdiv : q ∣ EuclidNumbers.Euclid n := by
      rw [he, pow_two, mul_assoc]
      exact dvd_mul_right _ _
    exact hl n q hn hq hqn hql hdiv (quotient_sum hq (by omega) hqn h)

end OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1_H2_R1
