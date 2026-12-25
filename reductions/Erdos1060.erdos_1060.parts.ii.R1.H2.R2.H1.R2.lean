import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R2
import Mathlib

/-!
# Reducing the count of compatible powerful factors in Erdős 1060

Choose one root x = c b for each label c σ(c). The primes that occur
exactly once determine b and hence the label. We may group by all
prime exponents up to any fixed cutoff B at a cost of at most
(1 + log₂ n)^(B+1). Within a group, cancel each prime power whose
exponent is positive and constant. Separation by primes occurring
once is preserved. The new target m is positive and at most n.

In the remaining family all primes exceed B. Take the largest prime P
in the roots and compare two roots in which its exponent differs.
The root with smaller exponent must supply P through its divisor sum.
A smaller prime q cannot do that through q+1, so the contributing
power of q has exponent at least two.

The two hypotheses ask for uniform bounds on the separated families
according to whether a square can supply P in this root. Each may
choose its own fixed cutoff, since the proof uses a larger common one.

Source: https://www.erdosproblems.com/1060
Parent reduction: PR #176428 by @William7743.
-/

-- Credit: @winsid96

namespace OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R2_H1_R2

open ArithmeticFunction Finset

/-- For a canonical split c b, the primes occurring exactly once recover b. -/
theorem recover {b c p : ℕ} (hc : c ≠ 0) (hb : Squarefree b) (cp : c.Coprime b)
    (h : ∀ q ∈ c.primeFactors, q^2 ∣ c) (hp : p.Prime) :
    (c*b).factorization p = 1 ↔ p ∈ b.primeFactors := by
  rw [Nat.factorization_mul hc hb.ne_zero, Finsupp.add_apply]
  by_cases hd : p ∣ b
  · have hnd : ¬ p ∣ c := by
      intro he
      exact hp.not_dvd_one (by rw [← cp.gcd_eq_one]; exact Nat.dvd_gcd he hd)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]
    exact iff_of_true (Nat.factorization_eq_one_of_squarefree hb hp hd)
      (Nat.mem_primeFactors.mpr ⟨hp,hd,hb.ne_zero⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hd, add_zero]
  have hnot : p ∉ b.primeFactors := fun h' => hd (Nat.dvd_of_mem_primeFactors h')
  refine iff_of_false (fun he => ?_) hnot
  have hpc := (hp.dvd_iff_one_le_factorization hc).mpr he.ge
  have := (hp.pow_dvd_iff_le_factorization hc).mp (h p (Nat.mem_primeFactors.mpr ⟨hp,hpc,hc⟩))
  omega

/-- Pick a root for every label. Distinct labels force different sets
of primes occurring exactly once in the chosen roots. -/
theorem choose_roots {n : ℕ} (hn : 0 < n) (I : Finset ℕ)
    (ht : ∀ t ∈ I, t ∣ n ∧ ∃ c ∈ t.divisors,
      (∀ p ∈ c.primeFactors, p^2 ∣ c) ∧ c * sigma 1 c = t ∧
      ∃ b ∈ (n/t).divisors, Squarefree b ∧ c.Coprime b ∧ b * sigma 1 b = n/t) :
    ∃ x : ℕ → ℕ, (∀ i ∈ I, x i * sigma 1 (x i) = n) ∧
      ∀ i ∈ I, ∀ j ∈ I, (∀ p : ℕ, p.Prime →
        ((x i).factorization p = 1 ↔ (x j).factorization p = 1)) → i = j := by
  have aux (t : ℕ) : ∃ y b : ℕ, t ∈ I → y * sigma 1 y = n ∧ Squarefree b ∧
      b * sigma 1 b = n/t ∧ ∀ p : ℕ, p.Prime →
        (y.factorization p = 1 ↔ p ∈ b.primeFactors) := by
    by_cases hti : t ∈ I
    · obtain ⟨hd,c,hc,hf,he,b,_,hb,cp,be⟩ := ht t hti
      have hc0 := (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hc).1
        (Nat.pos_of_dvd_of_pos hd hn)).ne'
      refine ⟨c*b,b,fun _ => ⟨?_,hb,be,fun _ hp => recover hc0 hb cp hf hp⟩⟩
      rw [isMultiplicative_sigma.map_mul_of_coprime cp, mul_mul_mul_comm c b, he, be]
      exact Nat.mul_div_cancel' hd
    exact ⟨0,0,fun h => (hti h).elim⟩
  choose x b hx using aux
  refine ⟨x,fun i hi => (hx i hi).1,?_⟩
  intro i hi j hj he
  obtain ⟨_,hbi,hfi,pi⟩ := hx i hi
  obtain ⟨_,hbj,hfj,pj⟩ := hx j hj
  have hsets : (b i).primeFactors = (b j).primeFactors := by
    ext p
    by_cases hp : p.Prime
    · rw [← pi p hp, ← pj p hp]
      exact he p hp
    exact iff_of_false (fun h => hp (Nat.prime_of_mem_primeFactors h))
      (fun h => hp (Nat.prime_of_mem_primeFactors h))
  have hb : b i = b j := by
    rw [← Nat.prod_primeFactors_of_squarefree hbi, ← Nat.prod_primeFactors_of_squarefree hbj, hsets]
  have hq : n/i = n/j := by rw [← hfi,hb,hfj]
  have hd := (ht i hi).1
  have hd' := (ht j hj).1
  have hk : 0 < n/j := Nat.pos_of_dvd_of_pos (by
    refine ⟨j,?_⟩
    rw [mul_comm, Nat.mul_div_cancel' hd']) hn
  apply Nat.eq_of_mul_eq_mul_right hk
  rw [Nat.mul_div_cancel' hd', ← hq, Nat.mul_div_cancel' hd]

/-- Cancelling a prime power that occurs with the same positive exponent
in every root preserves the separation of all labels. Iterate at a smaller
target until each positive exponent varies across the family. -/
theorem cancel_common {B D N : ℕ}
    (bound : ∀ m : ℕ, 0 < m → m ≤ N → ∀ (I : Finset ℕ) (x : ℕ → ℕ),
      (∀ i ∈ I, x i * sigma 1 (x i) = m) →
      (∀ i ∈ I, ∀ j ∈ I, (∀ p : ℕ, p.Prime →
        ((x i).factorization p = 1 ↔ (x j).factorization p = 1)) → i = j) →
      (∀ i ∈ I, ∀ p ∈ (x i).primeFactors, B < p ∧
        ∃ j ∈ I, (x j).factorization p ≠ (x i).factorization p) →
      I.card ≤ D)
    (n : ℕ) (hn : 0 < n) (hN : n ≤ N) (I : Finset ℕ) (x : ℕ → ℕ)
    (hx : ∀ i ∈ I, x i * sigma 1 (x i) = n)
    (sep : ∀ i ∈ I, ∀ j ∈ I, (∀ p : ℕ, p.Prime →
      ((x i).factorization p = 1 ↔ (x j).factorization p = 1)) → i = j)
    (fixed : ∀ i ∈ I, ∀ j ∈ I, ∀ p : ℕ, p ≤ B →
      (x i).factorization p = (x j).factorization p) : I.card ≤ D := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : ∀ i ∈ I, ∀ p ∈ (x i).primeFactors,
        ∃ j ∈ I, (x j).factorization p ≠ (x i).factorization p
    · refine bound n hn hN I x hx sep (fun i hi p hp => ⟨?_,h i hi p hp⟩)
      obtain ⟨j,hj,hne⟩ := h i hi p hp
      exact lt_of_not_ge fun hl => hne (fixed j hj i hi p hl)
    push Not at h
    obtain ⟨u,hu,p,hp,hv⟩ := h
    let e := (x u).factorization p
    let d := p^e
    let y := fun i => x i / d
    let z := d * sigma 1 d
    have pp := Nat.prime_of_mem_primeFactors hp
    have pos (i) (hi : i ∈ I) : x i ≠ 0 := by
      intro h0
      have := hx i hi
      rw [h0,zero_mul] at this
      omega
    have ep : 0 < e := pp.factorization_pos_of_dvd (pos u hu)
      (Nat.dvd_of_mem_primeFactors hp)
    have hd : 1 < d := one_lt_pow₀ pp.one_lt ep.ne'
    have dy (i) (hi : i ∈ I) : d * y i = x i := by
      apply Nat.mul_div_cancel'
      exact (pp.pow_dvd_iff_le_factorization (pos i hi)).2 (hv i hi).ge
    have cy (i) (hi : i ∈ I) : d.Coprime (y i) := by
      apply Nat.Coprime.pow_left e
      unfold y d e
      rw [← hv i hi]
      exact Nat.coprime_ordCompl pp (pos i hi)
    have hy (i) (hi : i ∈ I) : z * (y i * sigma 1 (y i)) = n := by
      unfold z
      rw [mul_mul_mul_comm, ← isMultiplicative_sigma.map_mul_of_coprime (cy i hi),
        dy i hi, hx i hi]
    have hz : 1 < z := by
      have : z ∣ n := ⟨_,(hy u hu).symm⟩
      exact hd.trans_le (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos this hn) (dvd_mul_right _ _))
    let m := n/z
    have hlt : m < n := Nat.div_lt_self hn hz
    have fy (i) (hi : i ∈ I) : y i * sigma 1 (y i) = m := by
      unfold m
      rw [← hy i hi, Nat.mul_div_cancel_left _ (by omega : 0 < z)]
    have hm : 0 < m := Nat.pos_of_dvd_of_pos (by
      rw [← fy u hu]; exact ⟨z,by rw [mul_comm]; exact (hy u hu).symm⟩) hn
    have val (i) (hi : i ∈ I) (q : ℕ) :
        (y i).factorization q = if q = p then 0 else (x i).factorization q := by
      unfold y d e
      rw [← hv i hi, Nat.factorization_ordCompl, Finsupp.erase_apply]
    refine ih m hlt hm (hlt.le.trans hN) y fy ?_ ?_
    · intro i hi j hj eq
      refine sep i hi j hj (fun q hq => ?_)
      by_cases hqp : q = p
      · rw [hqp, hv i hi, hv j hj]
      · simpa only [val i hi, val j hj, if_neg hqp] using eq q hq
    · intro i hi j hj q hq
      rw [val i hi, val j hj, fixed i hi j hj q hq]

theorem compensate {x y n P : ℕ} (hn : 0 < n) (hP : P.Prime)
    (hx : x * sigma 1 x = n) (hy : y * sigma 1 y = n)
    (h : x.factorization P < y.factorization P) : P ∣ sigma 1 x := by
  have xp : 0 < x * sigma 1 x := hx.symm ▸ hn
  have yp : 0 < y * sigma 1 y := hy.symm ▸ hn
  have xx : 0 < x := Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) xp
  have sx : 0 < sigma 1 x := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) xp
  have yy : 0 < y := Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) yp
  have sy : 0 < sigma 1 y := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) yp
  have eq := congrArg (fun a : ℕ => a.factorization P) (hx.trans hy.symm)
  simp only [Nat.factorization_mul xx.ne' sx.ne', Nat.factorization_mul yy.ne' sy.ne',
    Finsupp.add_apply] at eq
  apply (hP.dvd_iff_one_le_factorization sx.ne').mpr
  omega

/-- A prime does not divide the sum of divisors of its own powers. -/
theorem no_self {p : ℕ} (hp : p.Prime) (j : ℕ) : ¬ p ∣ sigma 1 (p^j) := by
  rw [sigma_one_apply_prime_pow hp, sum_range_succ', pow_zero]
  have hd : p ∣ ∑ i ∈ range j, p^(i+1) :=
    dvd_sum (fun i _ => dvd_pow_self p (Nat.succ_ne_zero i))
  intro h
  exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp h)

theorem smaller_source {x P : ℕ} (hx : x ≠ 0) (hp : P.Prime) (hp5 : 5 ≤ P)
    (hm : ∀ q ∈ x.primeFactors, q ≤ P) (hs : P ∣ sigma 1 x) :
    ∃ q ∈ x.primeFactors, q < P ∧ 2 ≤ x.factorization q ∧
      P ∣ sigma 1 (q ^ x.factorization q) := by
  rw [IsMultiplicative.multiplicative_factorization (sigma 1) isMultiplicative_sigma hx,
    Finsupp.prod, Nat.support_factorization, hp.prime.dvd_finsetProd_iff] at hs
  obtain ⟨q,hq,hd⟩ := hs
  have qp := Nat.prime_of_mem_primeFactors hq
  have hne : q ≠ P := by
    rintro rfl
    exact no_self hp _ hd
  have lt := lt_of_le_of_ne (hm q hq) hne
  refine ⟨q,hq,lt,?_,hd⟩
  have hq0 := qp.factorization_pos_of_dvd hx (Nat.dvd_of_mem_primeFactors hq)
  by_contra he
  rw [show x.factorization q = 1 by omega, sigma_one_apply_prime_pow qp] at hd
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one] at hd
  have := Nat.le_of_dvd (show 0 < 1+q by omega) hd
  have := hp.eq_two_or_odd
  have := qp.eq_two_or_odd
  omega

/-- Fixing the exponents of a finite set A of primes costs at most
one factor of 1 + log₂ n for each coordinate. -/
theorem group_exp (n D : ℕ) (hn : 0 < n) (x : ℕ → ℕ)
    (A I : Finset ℕ) (hx : ∀ i ∈ I, x i * sigma 1 (x i) = n)
    (bound : ∀ J : Finset ℕ, J ⊆ I →
      (∀ i ∈ J, ∀ j ∈ J, ∀ p ∈ A, (x i).factorization p = (x j).factorization p) →
      J.card ≤ D) :
    I.card ≤ D*(Nat.log 2 n+1)^A.card := by
  induction A using Finset.induction_on generalizing I with
  | empty =>
    simpa using bound I (Finset.Subset.refl _) (by simp)
  | @insert p A hp ih =>
    let f := fun i => (x i).factorization p
    have fr : ∀ i ∈ I, f i ∈ range (Nat.log 2 n+1) := by
      intro i hi
      rw [mem_range, Nat.lt_succ_iff]
      by_cases hpp : p.Prime
      · have hd : p^(f i) ∣ n := (Nat.ordProj_dvd (x i) p).trans ⟨_,(hx i hi).symm⟩
        exact Nat.le_log_of_pow_le (by decide)
          ((Nat.pow_le_pow_left hpp.two_le _).trans (Nat.le_of_dvd hn hd))
      · simp [f,Nat.factorization_eq_zero_of_not_prime _ hpp]
    have per (v : ℕ) (_ : v ∈ range (Nat.log 2 n+1)) :
        (I.filter fun i => f i = v).card ≤ D*(Nat.log 2 n+1)^A.card := by
      apply ih _ (fun i hi => hx i (mem_filter.mp hi).1)
      intro J hj hfix
      apply bound J (hj.trans (filter_subset _ _))
      intro i hi j hj' q hq
      rcases mem_insert.mp hq with rfl|hq
      · exact ((mem_filter.mp (hj hi)).2).trans (mem_filter.mp (hj hj')).2.symm
      exact hfix i hi j hj' q hq
    have cnt := card_le_mul_card_image_of_maps_to fr _ per
    rw [card_range] at cnt
    rw [card_insert_of_notMem hp,pow_succ,← mul_assoc]
    exact cnt

/-- The largest prime P is supplied by a smaller prime square in a root. -/
def H1 : Prop :=
  ∃ B a : ℕ, ∀ m : ℕ, 0 < m → ∀ (I : Finset ℕ) (x : ℕ → ℕ),
      (∀ i ∈ I, x i * sigma 1 (x i) = m) →
      (∀ i ∈ I, ∀ j ∈ I, (∀ p : ℕ, p.Prime →
        ((x i).factorization p = 1 ↔ (x j).factorization p = 1)) → i = j) →
      (∀ i ∈ I, ∀ p ∈ (x i).primeFactors, B < p ∧
        ∃ j ∈ I, (x j).factorization p ≠ (x i).factorization p) →
      ∀ P q : ℕ, P.Prime → q.Prime → q < P →
      (∀ i ∈ I, ∀ p ∈ (x i).primeFactors, p ≤ P) →
      ∀ i ∈ I, ∀ j ∈ I, (x j).factorization P < (x i).factorization P →
      (x j).factorization q = 2 → P ∣ q^2+q+1 →
      I.card ≤ (Nat.log 2 m+1)^a

/-- The largest prime P is supplied by a smaller prime power of exponent at least three. -/
def H2 : Prop :=
  ∃ B a : ℕ, ∀ m : ℕ, 0 < m → ∀ (I : Finset ℕ) (x : ℕ → ℕ),
      (∀ i ∈ I, x i * sigma 1 (x i) = m) →
      (∀ i ∈ I, ∀ j ∈ I, (∀ p : ℕ, p.Prime →
        ((x i).factorization p = 1 ↔ (x j).factorization p = 1)) → i = j) →
      (∀ i ∈ I, ∀ p ∈ (x i).primeFactors, B < p ∧
        ∃ j ∈ I, (x j).factorization p ≠ (x i).factorization p) →
      ∀ P q : ℕ, P.Prime → q.Prime → q < P →
      (∀ i ∈ I, ∀ p ∈ (x i).primeFactors, p ≤ P) →
      ∀ i ∈ I, ∀ j ∈ I, (x j).factorization P < (x i).factorization P →
      (∀ r ∈ (x j).primeFactors, r < P → (x j).factorization r = 2 → ¬ P ∣ r^2+r+1) →
      3 ≤ (x j).factorization q → P ∣ sigma 1 (q ^ (x j).factorization q) →
      I.card ≤ (Nat.log 2 m+1)^a

/-- A bound for separated families with varying exponents suffices. -/
theorem normalized (h1 : H1) (h2 : H2) :
    ∃ B a : ℕ, ∀ m : ℕ, 0 < m → ∀ (I : Finset ℕ) (x : ℕ → ℕ),
      (∀ i ∈ I, x i * sigma 1 (x i) = m) →
      (∀ i ∈ I, ∀ j ∈ I, (∀ p : ℕ, p.Prime →
        ((x i).factorization p = 1 ↔ (x j).factorization p = 1)) → i = j) →
      (∀ i ∈ I, ∀ p ∈ (x i).primeFactors, B < p ∧
        ∃ j ∈ I, (x j).factorization p ≠ (x i).factorization p) →
      I.card ≤ (Nat.log 2 m+1)^a := by
  obtain ⟨b₁,a₁,h₁⟩ := h1
  obtain ⟨b₂,a₂,h₂⟩ := h2
  refine ⟨b₁+b₂+4,a₁+a₂,?_⟩
  intro m hm I x hx sep hvar
  let S := I.biUnion fun i => (x i).primeFactors
  by_cases hem : S.Nonempty
  · let P := S.max' hem
    have hP : P ∈ S := S.max'_mem hem
    obtain ⟨u,hu,hpu⟩ := mem_biUnion.mp hP
    have prime := Nat.prime_of_mem_primeFactors hpu
    have high (i) (hi : i ∈ I) (p) (hp : p ∈ (x i).primeFactors) : p ≤ P :=
      le_max' S p (mem_biUnion.mpr ⟨i,hi,hp⟩)
    obtain ⟨hB,v,hv,hd⟩ := hvar u hu P hpu
    obtain ⟨i,hi,j,hj,hlt⟩ : ∃ i ∈ I, ∃ j ∈ I, (x j).factorization P < (x i).factorization P := by
      rcases lt_or_gt_of_ne hd with h|h
      · exact ⟨u,hu,v,hv,h⟩
      · exact ⟨v,hv,u,hu,h⟩
    have hs := compensate hm prime (hx j hj) (hx i hi) hlt
    have hz : x j ≠ 0 := by
      intro hev
      have := hx j hj
      rw [hev,zero_mul] at this
      omega
    have L : 0 < Nat.log 2 m + 1 := Nat.succ_pos _
    by_cases hsq : ∃ q ∈ (x j).primeFactors, q < P ∧ (x j).factorization q = 2 ∧ P ∣ q^2+q+1
    · obtain ⟨q,hq,hqp,he,hsp⟩ := hsq
      refine le_trans (h₁ m hm I x hx sep ?_ P q prime (Nat.prime_of_mem_primeFactors hq)
        hqp high i hi j hj hlt he hsp) (Nat.pow_le_pow_right L (by omega))
      intro t ht p hp
      obtain ⟨hl,hw⟩ := hvar t ht p hp
      exact ⟨by omega, hw⟩
    push Not at hsq
    obtain ⟨q,hq,hqp,he,hsq'⟩ := smaller_source hz prime (by omega) (high j hj) hs
    have qp := Nat.prime_of_mem_primeFactors hq
    have he3 : 3 ≤ (x j).factorization q := by
      by_contra hn
      have hq2 : (x j).factorization q = 2 := by omega
      apply hsq q hq hqp hq2
      rw [hq2, sigma_one_apply_prime_pow qp] at hsq'
      simpa [sum_range_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hsq'
    refine le_trans (h₂ m hm I x hx sep ?_ P q prime qp hqp high i hi j hj hlt hsq he3 hsq')
      (Nat.pow_le_pow_right L (by omega))
    intro t ht p hp
    obtain ⟨hl,hw⟩ := hvar t ht p hp
    exact ⟨by omega,hw⟩
  · have hone : I.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      refine sep i hi j hj (fun p hp => ?_)
      have hzero (k) (hk : k ∈ I) : (x k).factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        have nz : x k ≠ 0 := by
          intro he
          have := hx k hk
          rw [he,zero_mul] at this
          omega
        exact hem ⟨p,mem_biUnion.mpr ⟨k,hk,Nat.mem_primeFactors.mpr ⟨hp,hd,nz⟩⟩⟩
      rw [hzero i hi,hzero j hj]
    exact hone.trans (Nat.one_le_pow _ _ (Nat.succ_pos _))

open Filter

/-- Absorb the additive constant and the change of logarithm base. -/
theorem eventual_log : ∀ᶠ n : ℕ in atTop, (Nat.log 2 n : ℝ) + 1 ≤ (Real.log n)^2 := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop (1 / Real.log 2 + 1))]
    with n hn hL
  change 1 / Real.log 2 + 1 ≤ Real.log n at hL
  have hpow : (2:ℝ)^(Nat.log 2 n) ≤ n := by
    exact_mod_cast (Nat.pow_log_le_self 2 (show n ≠ 0 by omega))
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have h1 : (1:ℝ) ≤ Real.log n := by
    have : 0 < 1 / Real.log 2 := by positivity
    linarith
  calc
    _ ≤ Real.log n / Real.log 2 + Real.log n :=
      add_le_add ((le_div_iff₀ hp).mpr hlog) h1
    _ = (1 / Real.log 2 + 1) * Real.log n := by ring
    _ ≤ Real.log n * Real.log n := mul_le_mul_of_nonneg_right hL (by linarith)
    _ = _ := by ring

theorem family_card {B a : ℕ}
    (h : ∀ m : ℕ, 0 < m → ∀ (I : Finset ℕ) (x : ℕ → ℕ),
      (∀ i ∈ I, x i * sigma 1 (x i) = m) →
      (∀ i ∈ I, ∀ j ∈ I, (∀ p : ℕ, p.Prime →
        ((x i).factorization p = 1 ↔ (x j).factorization p = 1)) → i = j) →
      (∀ i ∈ I, ∀ p ∈ (x i).primeFactors, B < p ∧
        ∃ j ∈ I, (x j).factorization p ≠ (x i).factorization p) →
      I.card ≤ (Nat.log 2 m+1)^a)
    {n : ℕ} (hn : 0 < n) (I : Finset ℕ) (x : ℕ → ℕ)
    (hx : ∀ i ∈ I, x i * sigma 1 (x i) = n)
    (sep : ∀ i ∈ I, ∀ j ∈ I, (∀ p : ℕ, p.Prime →
      ((x i).factorization p = 1 ↔ (x j).factorization p = 1)) → i = j) :
    I.card ≤ (Nat.log 2 n+1)^(a+(B+1)) := by
  have single : ∀ m : ℕ, 0 < m → m ≤ n → ∀ (I : Finset ℕ) (x : ℕ → ℕ),
      (∀ i ∈ I, x i * sigma 1 (x i) = m) →
      (∀ i ∈ I, ∀ j ∈ I, (∀ p : ℕ, p.Prime →
        ((x i).factorization p = 1 ↔ (x j).factorization p = 1)) → i = j) →
      (∀ i ∈ I, ∀ p ∈ (x i).primeFactors, B < p ∧
        ∃ j ∈ I, (x j).factorization p ≠ (x i).factorization p) →
      I.card ≤ (Nat.log 2 n+1)^a := by
    intro m hm hmn K y hy hsep hvar
    exact (h m hm K y hy hsep hvar).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right hmn) 1) a)
  rw [pow_add, ← card_range (B+1)]
  apply group_exp n _ hn x (range (B+1)) I hx
  intro J sub hf
  exact cancel_common single n hn le_rfl J x
    (fun i hi => hx i (sub hi)) (fun i hi j hj => sep i (sub hi) j (sub hj))
    (fun i hi j hj p hp => hf i hi j hj p (mem_range.mpr (Nat.lt_succ_of_le hp)))

theorem cast_bound {k n d : ℕ} (hk : k ≤ (Nat.log 2 n+1)^d)
    (hl : (Nat.log 2 n : ℝ) + 1 ≤ (Real.log n)^2) :
    (k : ℝ) ≤ (Real.log n)^(2*d) := by
  have h : (k : ℝ) ≤ (((Nat.log 2 n+1)^d : ℕ) : ℝ) := Nat.cast_le.mpr hk
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one] at h
  rw [pow_mul]
  exact h.trans (pow_le_pow_left₀ (by positivity) hl _)

theorem main : H1 → H2 → OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R2.H1 := by
  classical
  intro h1 h2
  obtain ⟨B,a,h⟩ := normalized h1 h2
  refine ⟨2*(a+(B+1)),?_⟩
  filter_upwards [eventually_ge_atTop 1,eventual_log] with n hn hlog
  have aux (I : Finset ℕ) (hI : ∀ t ∈ I, t ∣ n ∧ ∃ c ∈ t.divisors,
      (∀ p ∈ c.primeFactors, p^2 ∣ c) ∧ c * sigma 1 c = t ∧
      ∃ b ∈ (n/t).divisors, Squarefree b ∧ c.Coprime b ∧ b * sigma 1 b = n/t) :
      (I.card : ℝ) ≤ (Real.log n)^(2*(a+(B+1))) := by
    obtain ⟨x,hx,sep⟩ := choose_roots hn I hI
    exact cast_bound (family_card (B := B) (a := a) h hn I x hx sep) hlog
  apply aux
  intro t ht
  exact ⟨(Nat.mem_divisors.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩

end OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R2_H1_R2
