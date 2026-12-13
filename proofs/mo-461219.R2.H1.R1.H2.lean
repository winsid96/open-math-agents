import OMAReductions.R_mo_461219_R2_H1_R1

-- Step mo-461219.R2.H1.R1.H2
-- Credit: @winsid96

/-!
Write U(n) for the largest power of 2 dividing σ(n), and set E = k+1.
For odd m the bound U(m) < 2m gives U(2^E-1) ≤ 2^E.
No prime divisor of 2^E+1 is 7 modulo 8. On numbers with this
restriction we prove U(m)^3 ≤ 8m². The required valuation budget then
forces E ≤ 10. In this range the budget on 2^E+1 alone eliminates
all cases except E = 3, 5, 7, whose Mersenne numbers are prime.
-/

namespace DyadicSigma
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/OeisA245212.conjecture.R1.H2.R2.H2.R1.H1.lean#L55-L133 (via LTS Wiki)
def geometric (a t : ℕ) : ℕ := ∑ j ∈ range t, a^j

lemma geometric_pos {a t : ℕ} (ht : 0 < t) : 0 < geometric a t := by
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨0,mem_range.mpr ht,by simp⟩

lemma val_odd {a : ℕ} (ha : a%2=1) : padicValNat 2 a = 0 := by
  exact padicValNat.eq_zero_of_not_dvd (by omega)

lemma val_mod_four {a : ℕ} (ha : a%4=2) : padicValNat 2 a = 1 := by
  have hp : a≠0 := by omega
  have hlow : 1 ≤ padicValNat 2 a := one_le_padicValNat_of_dvd hp (by omega)
  have hhigh : ¬ 2 ≤ padicValNat 2 a := by
    intro h
    have hh := (padicValNat_dvd_iff_le hp).mpr h
    norm_num only [pow_succ,pow_one] at hh
    omega
  omega

lemma geometric_mod_two {a : ℕ} (ha : a%2=1) (t : ℕ) :
    geometric a t % 2 = t%2 := by
  induction t with
  | zero => simp [geometric]
  | succ t ih =>
    simp only [geometric,sum_range_succ] at *
    rw [Nat.add_mod,ih,Nat.pow_mod,ha,one_pow]
    omega

lemma geometric_double (a t : ℕ) :
    geometric a (2*t) = (a^t+1)*geometric a t := by
  unfold geometric
  rw [show 2*t=t+t by omega,sum_range_add]
  simp only [pow_add]
  rw [←mul_sum]
  ring

lemma geometric_val {a : ℕ} (ha : a%4=1) {t : ℕ} (ht : 0 < t) :
    padicValNat 2 (geometric a t) = padicValNat 2 t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases he : t%2=1
    · rw [val_odd he]
      exact val_odd (by simpa only [he] using geometric_mod_two (a:=a) (by omega) t)
    · have ht0 : t%2=0 := by omega
      let r := t/2
      have hr : 0 < r := by dsimp [r]; omega
      have heq : t=2*r := by dsimp [r]; omega
      have hrlt : r < t := by omega
      have hm : (a^r+1)%4=2 := by
        rw [Nat.add_mod,Nat.pow_mod,ha,one_pow]
        norm_num
      have hh := ih r hrlt hr
      rw [heq,geometric_double,
        padicValNat.mul (by omega : a^r+1≠0) (geometric_pos hr).ne',
        val_mod_four hm,hh,
        padicValNat.mul (by decide : 2≠0) hr.ne',padicValNat_self]

lemma square_mod_four {a : ℕ} (ha : Odd a) : a^2%4=1 := by
  have ham : a%2=1 := Nat.odd_iff.mp ha
  have h : a%4=1 ∨ a%4=3 := by omega
  rw [Nat.pow_mod]
  rcases h with h|h <;> norm_num [h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/OeisA245212.conjecture.R1.H2.R2.H2.R1.H1.lean#L225-L235 (via LTS Wiki)
lemma geometric_alternate (a t : ℕ) :
    geometric a (2*t) = (a+1)*geometric (a^2) t := by
  induction t with
  | zero => simp [geometric]
  | succ t ih =>
    have hg (x n : ℕ) : geometric x (n+1)=geometric x n+x^n := by
      simp [geometric,sum_range_succ]
    rw [show 2*(t+1)=2*t+1+1 by omega,hg,hg,hg,ih]
    rw [pow_add,pow_one,←pow_mul]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/OeisA245212.conjecture.R1.H2.R2.H2.R1.H1.lean#L278-L301 (via LTS Wiki)
lemma sigma_prime (p e : ℕ) (hp : p.Prime) :
    σ 1 (p^e) = geometric p (e+1) := by
  rw [sigma_apply_prime_pow hp]
  simp [geometric]

lemma val_prod (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p∈s, 0 < f p) :
    padicValNat 2 (∏ p∈s, f p) = ∑ p∈s, padicValNat 2 (f p) := by
  simpa only [Nat.factorization_def _ Nat.prime_two] using
    (Nat.factorization_prod_apply (p:=2) (S:=s) (g:=f) (fun p hp => (hf p hp).ne'))

lemma multiplicative_product (f : ArithmeticFunction ℕ) (hf : f.IsMultiplicative)
    {m : ℕ} (hm : m≠0) :
    f m = ∏ p∈m.primeFactors, f (p^(m.factorization p)) := by
  simpa only [Nat.prod_factorization_eq_prod_primeFactors] using
    hf.multiplicative_factorization f hm

lemma odd_factor {m p : ℕ} (hm : Odd m) (hp : p∈m.primeFactors) : Odd p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  rcases hprime.eq_two_or_odd with htwo|hodd
  · subst p
    have hd := Nat.dvd_of_mem_primeFactors hp
    have ho := Nat.odd_iff.mp hm
    omega
  · exact Nat.odd_iff.mpr hodd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R2.H1.R2.H1.R3.lean#L315-L350 (via LTS Wiki)
theorem not_dvd_two_pow_add_one_of_mod_eight_eq_seven {p m : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 7) : ¬ p ∣ 2 ^ m + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hsq : IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]
    exact Or.inr (by omega)
  obtain ⟨x, hx⟩ := hsq
  have hx2 : x ^ 2 = (2 : ZMod p) := by rw [sq]; exact hx.symm
  intro hd
  have e := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at e
  have h : (x^m)^2 = (-1 : ZMod p) := by
    rw [← pow_mul,mul_comm,pow_mul,hx2]
    exact eq_neg_of_add_eq_zero_left e
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one h (by omega)

abbrev U (m : ℕ) := 2 ^ padicValNat 2 (σ 1 m)
abbrev V (m : ℕ) := 2 ^ padicValNat 2 m

lemma uv_le (m : ℕ) (hm : 0 < m) : V m ≤ m :=
  Nat.le_of_dvd hm ((padicValNat_dvd_iff_le hm.ne').mpr le_rfl)

lemma u_prod {m : ℕ} (hm : m ≠ 0) :
    U m = ∏ p ∈ m.primeFactors, U (p ^ m.factorization p) := by
  have nz (p : ℕ) (hp : p ∈ m.primeFactors) : 0 < σ 1 (p ^ m.factorization p) :=
    sigma_pos_iff.mpr (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
  unfold U
  rw [multiplicative_product (σ 1) isMultiplicative_sigma hm,
    val_prod _ _ nz, Finset.prod_pow_eq_pow_sum]

lemma u_even {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : ¬Odd e) :
    U (p^e) = 1 := by
  have ev : e%2 ≠ 1 := mt Nat.odd_iff.mpr he
  have h := geometric_mod_two (Nat.odd_iff.mp ho) (e+1)
  unfold U
  rw [sigma_prime p e hp, val_odd (show geometric p (e+1)%2=1 by omega),pow_zero]

lemma u_odd {p t : ℕ} (hp : p.Prime) (ho : Odd p) :
    U (p^(2*t+1)) = V (p+1) * V (t+1) := by
  unfold U V
  rw [sigma_prime p _ hp,show 2*t+1+1=2*(t+1) by omega,geometric_alternate,
    padicValNat.mul (by omega : p+1≠0) (geometric_pos (by omega : 0<t+1)).ne',
    geometric_val (square_mod_four ho) (by omega),pow_add]

lemma u_single {p : ℕ} (hp : p.Prime) (ho : Odd p) : U p = V (p+1) := by
  simpa [V] using u_odd (t:=0) hp ho

/-- A block can exceed its argument only for a single Mersenne prime. -/
lemma u_extra {p e : ℕ} (hp : p.Prime) (ho : Odd p) (hExtra : p^e < U (p^e)) :
    e=1 ∧ U (p^e) = p+1 := by
  by_cases he : Odd e
  · obtain ⟨t,rfl⟩ := he
    by_cases ht : t=0
    · subst t
      norm_num only [mul_zero,zero_add,pow_one] at hExtra ⊢
      rw [u_single hp ho] at hExtra ⊢
      have := uv_le (p+1) (by omega)
      exact ⟨trivial, by omega⟩
    · rw [u_odd hp ho] at hExtra
      have hp2 := hp.two_le
      have ht2 : t+1 ≤ p^t :=
        (Nat.lt_two_pow_self (n:=t)).trans_le (Nat.pow_le_pow_left hp2 t)
      have hpt : p+1 ≤ p*p^t := by nlinarith only [hp2,ht2,show 0<t by omega]
      have hs : V (p+1)*V (t+1) ≤ p^(2*t+1) := by
        calc
          _ ≤ (p*p^t)*p^t := Nat.mul_le_mul ((uv_le _ (by omega)).trans hpt)
            ((uv_le _ (by omega)).trans ht2)
          _ = _ := by rw [pow_succ, two_mul, pow_add]; ring
      exact (not_lt.mpr hs hExtra).elim
  · rw [u_even hp ho he] at hExtra
    exact (not_lt.mpr (Nat.one_le_pow _ _ hp.pos) hExtra).elim

/-- If a prime power gives an excess factor, the prime is Mersenne.
Taking these primes in increasing order at least doubles the next
admissible value of p+1. The surplus needed for the remaining product
therefore falls by a factor of two. -/
lemma linear_aux (n : ℕ) (ho : Odd n) (s : Finset ℕ) (hs : s ⊆ n.primeFactors)
    (a : ℕ) (ha : 2 ≤ a)
    (hl : ∀ p ∈ s, p ^ n.factorization p < U (p ^ n.factorization p) → 2^a ≤ p+1) :
    (2^a-2) * (∏ p ∈ s, U (p ^ n.factorization p)) <
    2^a * (∏ p ∈ s, p ^ n.factorization p) := by
  induction s using Finset.induction_on_min generalizing a with
  | empty =>
    have h : 0 < 2^a := by positivity
    simp only [prod_empty, mul_one]
    omega
  | insert p s lt ih =>
    have pm := hs (mem_insert_self _ _)
    have hp := Nat.prime_of_mem_primeFactors pm
    have sn : s ⊆ n.primeFactors := (subset_insert p s).trans hs
    have ne : p ∉ s := fun h => (lt p h).false
    rw [prod_insert ne, prod_insert ne]
    by_cases hExtra : p ^ n.factorization p < U (p ^ n.factorization p)
    · obtain ⟨e,u⟩ := u_extra hp (odd_factor ho pm) hExtra
      have bound := hl p (mem_insert_self _ _) hExtra
      have nxt : ∀ q ∈ s, q ^ n.factorization q < U (q ^ n.factorization q) → 2^(a+1) ≤ q+1 := by
        intro q hq oq
        obtain ⟨_,uq⟩ := u_extra (Nat.prime_of_mem_primeFactors (sn hq)) (odd_factor ho (sn hq)) oq
        have ge : 2^a < U (q ^ n.factorization q) := by
          rw [uq]
          exact lt_of_le_of_lt bound (Nat.succ_lt_succ (lt q hq))
        unfold U at ge
        rw [← uq]
        exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_of_lt
          ((pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp ge))
      have step := ih sn (a+1) (by omega) nxt
      have pos : 1 ≤ 2^a := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ,show 2^a*2-2=(2^a-1)*2 by omega] at step
      let b := ∏ q ∈ s, U (q ^ n.factorization q)
      let c := ∏ q ∈ s, q ^ n.factorization q
      have r : (2^a-1)*b < 2^a*c := by
        change (2^a-1)*2*b < 2^a*2*c at step
        nlinarith only [step]
      have big : 2 ≤ 2^a := by
        simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ a by omega)
      have le : (2^a-2)*(p+1) ≤ p*(2^a-1) := by
        have e1 : 2^a-1 = 2^a-2+1 := by omega
        rw [e1, mul_add, mul_add]
        rw [mul_comm (2^a-2) p]
        omega
      rw [u,e,pow_one]
      calc
        _ = (2^a-2)*(p+1)*b := (mul_assoc _ _ _).symm
        _ ≤ p*(2^a-1)*b := Nat.mul_le_mul_right _ le
        _ = p*((2^a-1)*b) := mul_assoc _ _ _
        _ < p*(2^a*c) := Nat.mul_lt_mul_of_pos_left r hp.pos
        _ = 2^a*(p*c) := by ring
    · have step := ih sn a ha (fun q hq => hl q (mem_insert_of_mem hq))
      have pos : 0 < p ^ n.factorization p := pow_pos hp.pos _
      calc
        _ ≤ (2^a-2) * (p ^ n.factorization p * (∏ q ∈ s, U (q ^ n.factorization q))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_of_not_gt hExtra))
        _ = p ^ n.factorization p * ((2^a-2) * (∏ q ∈ s, U (q ^ n.factorization q))) := by ring
        _ < p ^ n.factorization p * (2^a * (∏ q ∈ s, q ^ n.factorization q)) :=
          Nat.mul_lt_mul_of_pos_left step pos
        _ = _ := by ring

/-- Integer form of the 2-adic upper bound for odd arguments.
Compare Amdeberhan, Moll, Sharma and Villamizar, arXiv:2007.03088, Thm 1.3. -/
lemma linear (n : ℕ) (ho : Odd n) : U n < 2*n := by
  have h := linear_aux n ho n.primeFactors (Subset.refl _) 2 le_rfl
    (by
      intro p hp _
      have h := Nat.odd_iff.mp (odd_factor ho hp)
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega)
  rw [← u_prod ho.pos.ne', ← Nat.prod_primeFactors_pow_factorization ho.pos.ne'] at h
  omega

lemma cube_base (p : ℕ) (hp : p.Prime) (ho : Odd p) (ok : p % 8 ≠ 7) :
    V (p+1)^3 ≤ (if p=3 then 8 else 1) * p^2 := by
  have h4 : V (p+1) ≤ 4 := by
    have lt : padicValNat 2 (p+1) < 3 := by
      by_contra! h
      have d := (padicValNat_dvd_iff_le (by omega : p+1 ≠ 0)).mpr h
      norm_num at d
      omega
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show padicValNat 2 (p+1) ≤ 2 by omega)
  have c := Nat.pow_le_pow_left h4 3
  have od := Nat.odd_iff.mp ho
  have := hp.two_le
  by_cases hl : 8 ≤ p
  · rw [if_neg (by omega), one_mul]
    exact c.trans (Nat.pow_le_pow_left hl 2)
  rcases (show p=3 ∨ p=5 by omega) with rfl|rfl
  · norm_num at c ⊢
    exact c.trans (by decide)
  · have v : padicValNat 2 (5+1) = 1 := val_mod_four (by decide)
    unfold V
    rw [v]; norm_num

lemma cube_block (p e : ℕ) (hp : p.Prime) (ho : Odd p) (ok : p % 8 ≠ 7) :
    U (p^e)^3 ≤ (if p=3 then 8 else 1) * (p^e)^2 := by
  by_cases he : Odd e
  · obtain ⟨t,rfl⟩ := he
    have ht : V (t+1) ≤ p^t :=
      (uv_le (t+1) (by omega)).trans
        ((Nat.lt_two_pow_self (n:=t)).trans_le (Nat.pow_le_pow_left hp.two_le t))
    have h3 : V (t+1)^3 ≤ (p^t)^4 :=
      (Nat.pow_le_pow_left ht 3).trans (Nat.pow_le_pow_right (pow_pos hp.pos t) (by decide))
    rw [u_odd hp ho,mul_pow]
    refine (Nat.mul_le_mul (cube_base p hp ho ok) h3).trans ?_
    rw [pow_succ, two_mul, pow_add]
    exact le_of_eq (by ring)
  · rw [u_even hp ho he,one_pow]
    have h := Nat.one_le_pow 2 (p^e) (pow_pos hp.pos e)
    split <;> omega

lemma one_three (s : Finset ℕ) : (∏ p ∈ s, if p=3 then 8 else 1 : ℕ) ≤ 8 := by
  by_cases h : 3 ∈ s
  · rw [prod_eq_single_of_mem 3 h (fun p _ ne => if_neg ne)]
    simp
  · rw [prod_eq_one (fun p hp => if_neg (by intro e; exact h (e ▸ hp)))]
    decide

/-- If all primes dividing an odd integer avoid 7 mod 8, only the block
at 3 needs the exceptional factor 8, irrespective of its exponent. -/
lemma cube (n : ℕ) (ho : Odd n) (ok : ∀ p ∈ n.primeFactors, p%8 ≠ 7) :
    U n ^ 3 ≤ 8 * n ^ 2 := by
  rw [u_prod ho.pos.ne']
  have h := prod_le_prod (s:=n.primeFactors) (fun _ _ => Nat.zero_le _)
    (fun p hp => cube_block p (n.factorization p) (Nat.prime_of_mem_primeFactors hp)
      (odd_factor ho hp) (ok p hp))
  rw [prod_mul_distrib,prod_pow,prod_pow,← Nat.prod_primeFactors_pow_factorization ho.pos.ne'] at h
  exact h.trans (Nat.mul_le_mul_right _ (one_three _))

lemma sig_p {p : ℕ} (hp : p.Prime) : σ 1 p = 1+p := by
  simpa [sum_range_succ] using sigma_one_apply_prime_pow (i:=1) hp

lemma small (k : ℕ) (h : 2 ≤ k) (le : k ≤ 9)
    (dv : 2^(k-1) ∣ σ 1 (2^(k+1)+1)) : (2^(k+1)-1).Prime := by
  interval_cases k
  · norm_num
  · change 4 ∣ σ 1 17 at dv
    rw [sig_p (by norm_num : Nat.Prime 17)] at dv
    norm_num at dv
  · norm_num
  · change 16 ∣ σ 1 (5*13) at dv
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 13),
      sig_p (by norm_num : Nat.Prime 5), sig_p (by norm_num : Nat.Prime 13)] at dv
    norm_num at dv
  · norm_num
  · norm_num at dv
    rw [sig_p (by norm_num : Nat.Prime 257)] at dv
    norm_num at dv
  · change 128 ∣ σ 1 (3^3*19) at dv
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3) 19),
      sigma_one_apply_prime_pow Nat.prime_three,sig_p (by norm_num : Nat.Prime 19)] at dv
    norm_num [sum_range_succ] at dv
  · norm_num at dv
    rw [show 1025 = 5^2*41 by norm_num] at dv
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5^2) 41),
      sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5),sig_p (by norm_num : Nat.Prime 41)] at dv
    norm_num [sum_range_succ] at dv

theorem dyadic (k : ℕ) (hk : 2 ≤ k)
    (budget : 2*k ≤ (σ 1 (2^(k+1)-1)).factorization 2 + (σ 1 (2^(k+1)+1)).factorization 2) :
    (2^(k+1)-1).Prime := by
  have p : 1 < (2:ℕ)^(k+1) := one_lt_pow₀ (by decide) (by omega)
  have d : 2 ∣ 2^(k+1) := dvd_pow_self _ (by omega)
  have left : Odd (2^(k+1)-1) := Nat.odd_iff.mpr (by omega)
  have right : Odd (2^(k+1)+1) := Nat.odd_iff.mpr (by omega)
  rw [Nat.factorization_def _ Nat.prime_two,Nat.factorization_def _ Nat.prime_two] at budget
  have l : padicValNat 2 (σ 1 (2^(k+1)-1)) < k+1+1 := by
    apply (pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp
    exact (linear _ left).trans (by rw [pow_succ' 2 (k+1)]; omega)
  have r : k-1 ≤ padicValNat 2 (σ 1 (2^(k+1)+1)) := by omega
  by_cases le : k ≤ 9
  · exact small k hk le ((padicValNat_dvd_iff_le (sigma_pos_iff.mpr right.pos).ne').mpr r)
  have h := cube _ right (fun p hp bad =>
    not_dvd_two_pow_add_one_of_mod_eight_eq_seven (Nat.prime_of_mem_primeFactors hp)
      bad (Nat.dvd_of_mem_primeFactors hp))
  have ub : (2^(k-1))^3 ≤ (U (2^(k+1)+1))^3 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0<2) r) 3
  have strict : (2^(k-1))^3 < (2^(k-1))^3 := by
    calc
      _ ≤ 8 * (2^(k+1)+1)^2 := ub.trans h
      _ < 8 * (2^(k+2))^2 := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (by rw [pow_succ 2 (k+1)]; omega) (by decide)) (by decide)
      _ = 2^(3+(k+2)*2) := by rw [pow_add 2 3,pow_mul]; rfl
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.lt_irrefl _ strict).elim

end DyadicSigma

theorem OMA.solution : OMA.R_mo_461219_R2_H1_R1.H2 := by
  exact DyadicSigma.dyadic
