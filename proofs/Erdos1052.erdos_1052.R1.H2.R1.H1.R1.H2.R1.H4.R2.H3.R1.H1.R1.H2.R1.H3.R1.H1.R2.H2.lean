import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R2
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R1.H2.R1.H3.R1.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R1.H2.R1.H3.R1.H1.R2
-- Credit: @winsid96
-- H2 := ∀ e : ℕ, 194≤e → (e%4=2 ∨ 8192∣e) → ∀ p : ℕ, p.Prime → ∃ B L : ℕ, 0<L ∧     ∀ (a : ℕ) (P : Finset ℕ), 64≤a → a%4=2 → (∀ r∈P, r.Prime ∧ r≠2) → 11∉P →     ({3,5,7,31,43,61,127,241}:Finset ℕ) ⊆ P → 13∉P →     (2^a+1)*(1+11^e)*∏ r∈P,(r+1) = 2^(a+1)*11^e*∏ r∈P,r →     ∀ b : ℕ, p^((b+1)*L)∣a/2 →       ∃ i ∈ Ioc (b*L) ((b+1)*L), ∃ r ∈ P, orderOf (2:ZMod r)=4*p^i ∧         ∃ d ∈ Icc 3 B, d.Prime ∧ d∣r+1

/-!
# Counting factors of the half-index in the repeated-eleven case

We prove a stronger assertion than the required block statement.
Count prime factors of a/2 with multiplicity, counting factors in the
class one modulo three twice. The total is at most 13 + 2 floor(e/616).

Pair factors in the class two modulo three. Growth by each pair or by
a factor in the class one gives a quotient of two numbers 4^m + 1.
For each quotient, remove its contributing primes from the balance
and continue on the complement. These sets are disjoint. At most five
meet the forced primes after removing 3 and 5.

On every other step the Mersenne estimate of @PiggeryStudio excludes
zero expenditure of eleven. A dyadic comparison excludes expenditure
from 1 through 615. Thus even with mixed prime bases there are at most
5 + floor(e/616) such steps in all, including the exceptional ones.

Take the block length one above the multiplicity bound. Then even the
first block would require a prime power that cannot divide a/2.
-/

namespace Erdos1052BlockCost
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e4caba5e0c90e6f57049d7d8dbd9872fb1fd7384/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.lean (via LTS Wiki)
-- Credit: @PiggeryStudio
-- Adapted from Erdos1052PrimeChains. Here each balance concerns just
-- one cut. Its multiplier and exponent of two are arbitrary, and the
-- endpoint estimate also covers a possibly empty set.

theorem forcedMember {a e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2)
    (hr : r.Prime) (h2 : r ≠ 2) (h11 : r ≠ 11)
    (hright : r ∣ 2^a*11^e*(∏ p ∈ P, p)) : r ∈ P := by
    rcases hr.dvd_mul.mp hright with h | h
    · rcases hr.dvd_mul.mp h with h | h
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))).elim
      · exact (h11 ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h))).elim
    · obtain ⟨q,hq,hdiv⟩ := (hr.prime.dvd_finsetProd_iff _).mp h
      exact (Nat.prime_dvd_prime_iff_eq hr (hP q hq).1).mp hdiv ▸ hq

theorem simplePrimeSquareImpossible {a e r : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, Nat.Prime x ∧ x ≠ 2)
    (hr : r.Prime) (h2 : r ≠ 2) (h11 : r ≠ 11)
    (h : r^2 ∣ 2^a*11^e*(∏ x ∈ P, x)) : False := by
  have hd : r ∣ 2^a*11^e*(∏ x ∈ P, x) :=
    by simpa only [pow_one] using (pow_dvd_pow r (by decide : 1 ≤ 2)).trans h
  have hmem := forcedMember hP hr h2 h11 hd
  have split : (∏ x ∈ P, x) = (∏ x ∈ P.erase r, x) * r :=
    (Finset.prod_erase_mul _ _ hmem).symm
  rw [split, ← Nat.mul_assoc, pow_two] at h
  have hr' := Nat.dvd_of_mul_dvd_mul_right hr.pos h
  exact (Finset.notMem_erase r P) (forcedMember (fun x hx => hP x (Finset.mem_of_mem_erase hx)) hr h2 h11 hr')

def Edge (P : Finset ℕ) (source target : ℕ) : Prop :=
  source ∈ P ∧ target ∈ P ∧ target ∣ source + 1

def Endpoint (P : Finset ℕ) (r : ℕ) : Prop :=
  r ∈ P ∧ ∀ t, ¬ Edge P r t

theorem noSharedParent {a e R : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, Nat.Prime x ∧ x ≠ 2) (h11 : 11 ∉ P)
    (bal : R*(∏ x ∈ P, (x+1)) = 2^a*11^e*(∏ x ∈ P, x))
    {r t u : ℕ} (h1 : Edge P r u) (h2 : Edge P t u) : r=t := by
  by_contra ne
  have sub : ({r,t} : Finset ℕ) ⊆ P := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact h1.1
    · exact h2.1
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x+1) sub
  have hprod : (r+1)*(t+1) ∣ ∏ x ∈ P, (x+1) := by simpa [ne] using both
  have sq : u^2 ∣ ∏ x ∈ P, (x+1) := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul h1.2.2 h2.2.2).trans hprod
  have whole := sq.trans (dvd_mul_left _ (R))
  rw [bal] at whole
  exact simplePrimeSquareImpossible hP (hP u h1.2.1).1 (hP u h1.2.1).2
    (fun h => h11 (h ▸ h1.2.1)) whole

def mersenneMembers (P : Finset ℕ) : Finset ℕ :=
  P.filter (fun t => (t+1).primeFactors ⊆ {2})

theorem mem_mersenneMembers {P : Finset ℕ} {t : ℕ} (mem : t ∈ mersenneMembers P) :
    ∃ l : ℕ, t+1 = 2^l := by
  have subset : (t+1).primeFactors ⊆ {2} := (Finset.mem_filter.mp mem).2
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero t) ?_⟩
  intro q prime hd
  exact Finset.mem_singleton.mp (subset (Nat.mem_primeFactors.mpr ⟨prime, hd, Nat.succ_ne_zero t⟩))

theorem terminalType {a e t R : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, Nat.Prime x ∧ x ≠ 2)
    (bal : R*(∏ x ∈ P, (x+1)) = 2^a*11^e*(∏ x ∈ P, x))
    (endpoint : Endpoint P t) :
    11 ∣ t+1 ∨ t ∈ mersenneMembers P := by
  by_cases h11 : 11 ∣ t+1
  · exact Or.inl h11
  · right
    refine Finset.mem_filter.mpr ⟨endpoint.1, ?_⟩
    intro q hq
    by_contra h
    have q2 : q ≠ 2 := fun eq => h (Finset.mem_singleton.mpr eq)
    obtain ⟨prime, hd, _⟩ := Nat.mem_primeFactors.mp hq
    have q11 : q ≠ 11 := fun eq => h11 (eq ▸ hd)
    have hwhole : q ∣ 2^a*11^e*(∏ x ∈ P, x) := by
      rw [← bal]
      exact (hd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) endpoint.1)).trans
        (dvd_mul_left _ _)
    exact endpoint.2 q ⟨endpoint.1, forcedMember hP prime q2 q11 hwhole, hd⟩

def ratio (F : Finset ℕ) : ℚ := ∏ q ∈ F, (1+1/(q : ℚ))

theorem ratio_quotient {F : Finset ℕ} (pos : ∀ q ∈ F, 0 < q) :
    ratio F = (∏ q ∈ F, ((q : ℚ)+1)) / ∏ q ∈ F, (q : ℚ) := by
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have qp : (0 : ℚ) < q := by exact_mod_cast pos q hq
  field_simp

theorem ratio_factor_le {F : Finset ℕ} {q : ℕ} (hq : q ∈ F) :
    1+1/(q : ℚ) ≤ ratio F := by
  simpa only [ratio, Finset.prod_singleton] using
    (Finset.prod_le_prod_of_subset_of_one_le
      (f := fun t : ℕ => 1+1/(t : ℚ)) (Finset.singleton_subset_iff.mpr hq)
      (fun t _ => by positivity) (fun t _ _ => le_add_of_nonneg_right (by positivity)))

theorem clean_ratio_estimate {B D R : ℚ} {n u p : ℕ}
    (hb : B = (2 : ℚ)^n) (big : 4 ≤ B) (hp : 3 ≤ p)
    (hD : D = (B^p+1)/(B+1)) (hR : R = (2 : ℚ)^u/D)
    (oneR : 1 ≤ R) (twoR : R < 2) :
    R < 1+1/B ∧ 2/(3*B) < 1-1/R := by
  let T := B^(p-1)
  have Bpos : 0 < B := by linarith
  have B1 : 1 ≤ B := by linarith
  have hBp : B^p = T*B := by
    change B^p = B^(p-1)*B
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have tLower : 4*B ≤ T := by
    calc
      4*B ≤ B^2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right big Bpos.le
      _ ≤ T := pow_le_pow_right₀ B1 (by omega)
  have Tpos : 0 < T := by dsimp [T]; positivity
  have T1 : 1 < T := by linarith
  have plus : 0 < B+1 := by positivity
  have hDmul : D*(B+1) = T*B+1 := by
    rw [hD, hBp, div_mul_cancel₀ _ plus.ne']
  have dLow : T/2 < D := by
    apply (mul_lt_mul_iff_left₀ plus).mp
    rw [hDmul]
    nlinarith [mul_nonneg (show 0 ≤ B-1 by linarith) Tpos.le]
  have dHigh : D < T := by
    apply (mul_lt_mul_iff_left₀ plus).mp
    rw [hDmul]
    linarith
  have Dpos : 0 < D := lt_trans (by positivity) dLow
  have powLow : D ≤ (2 : ℚ)^u := by
    rw [hR] at oneR
    simpa only [one_mul] using (le_div_iff₀ Dpos).mp oneR
  have powHigh : (2 : ℚ)^u < 2*D := by
    rw [hR] at twoR
    exact (div_lt_iff₀ Dpos).mp twoR
  let v := n*(p-1)
  have tPow : T = (2 : ℚ)^v := by simp only [T, v, hb, pow_mul]
  have same : u = v := by
    by_contra! ne
    rcases lt_or_gt_of_ne ne with lower | upper
    · have powLe : (2 : ℚ)^(u+1) ≤ (2 : ℚ)^v :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [← tPow, pow_succ] at powLe
      linarith
    · have powLe : (2 : ℚ)^(v+1) ≤ (2 : ℚ)^u :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ, ← tPow] at powLe
      linarith
  rw [same, ← tPow] at hR
  constructor
  · have upper : T/D < (B+1)/B := by
      apply (div_lt_div_iff₀ Dpos Bpos).mpr
      linarith only [hDmul]
    rw [hR]
    convert upper using 1
    field_simp
  · have hInv : 1/R = D/T := by rw [hR, one_div_div]
    have eq : 1-D/T = (T-1)/(T*(B+1)) := by
      rw [hD, hBp]
      field_simp
      ring
    rw [hInv, eq]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (show 0 ≤ B-3 by linarith) Tpos.le]


def weight (q : ℕ) : ℚ := 1/((q : ℚ)-1)

theorem ratio_complement_le_sum (F : Finset ℕ) :
    1-1/ratio F ≤ ∑ q ∈ F, 1/(q : ℚ) := by
  classical
  induction F using Finset.induction_on with
  | empty => norm_num [ratio]
  | insert q T qT IH =>
      simp only [ratio, Finset.prod_insert qT, one_div, mul_inv_rev, Finset.sum_insert qT] at *
      let x := (q : ℚ)⁻¹
      let y := (1+x)⁻¹
      let S := ∑ t ∈ T, (t : ℚ)⁻¹
      let I := (∏ t ∈ T, (1+(t : ℚ)⁻¹))⁻¹
      change 1-I*y ≤ x+S
      change 1-I ≤ S at IH
      have hx : 0 ≤ x := by dsimp [x]; positivity
      have hx1 : 0 < 1+x := by positivity
      have hy : 0 ≤ y := by dsimp [y]; positivity
      have hy1 : y ≤ 1 := by
        dsimp [y]
        rw [← one_div]
        apply (div_le_iff₀ hx1).mpr
        linarith
      have hS : 0 ≤ S := Finset.sum_nonneg (fun t _ => by positivity)
      have low : 1-y ≤ x := by
        have he : y*(1+x) = 1 := inv_mul_cancel₀ hx1.ne'
        apply (mul_le_mul_iff_left₀ hx1).mp
        rw [sub_mul, he]
        nlinarith [sq_nonneg x]
      calc
        1-I*y = (1-y)+(1-I)*y := by ring
        _ ≤ x+S := add_le_add low
          ((mul_le_mul_of_nonneg_right IH hy).trans (mul_le_of_le_one_right hS hy1))

theorem edge_weight {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    {q t : ℕ} (edge : Edge P q t) : weight q ≤ weight t / 2 := by
  have qp := (hP q edge.1).1.one_lt
  have tp := (hP t edge.2.1).1.one_lt
  obtain ⟨k, hk⟩ := (hP q edge.1).1.odd_of_ne_two (hP q edge.1).2
  have even : 2 ∣ q+1 := ⟨k+1, by omega⟩
  have cop := ((hP t edge.2.1).1.odd_of_ne_two (hP t edge.2.1).2).coprime_two_right
  have le := Nat.le_of_dvd (Nat.succ_pos q)
    (cop.mul_dvd_of_dvd_of_dvd edge.2.2 even)
  have rle : (2 : ℚ)*(t : ℚ) ≤ (q : ℚ)+1 := by
    exact_mod_cast (show 2*t ≤ q+1 by omega)
  have pq : (0 : ℚ) < (q : ℚ)-1 := sub_pos.mpr (by exact_mod_cast qp)
  have pt : (0 : ℚ) < 2*((t : ℚ)-1) :=
    mul_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast tp))
  unfold weight
  rw [show 1/((t : ℚ)-1)/2 = 1/(2*((t : ℚ)-1)) by
    rw [div_div, mul_comm ((t : ℚ)-1) 2]]
  apply (div_le_div_iff₀ pq pt).mpr
  linarith

noncomputable def endpoints (P : Finset ℕ) : Finset ℕ := by
  classical
  exact P.filter (Endpoint P)

-- Charge each nonendpoint to one child. Distinct parents charge distinct children.

theorem region_weight {U R : ℕ} {F : Finset ℕ}
    (hP : ∀ q ∈ F, q.Prime ∧ q ≠ 2) (h11 : 11 ∉ F) (bal : R*(∏ q ∈ F,(q+1)) = 2^U*11^0*(∏ q ∈ F,q)) :
    (∑ q ∈ F, 1/(q : ℚ)) ≤
      2*∑ q ∈ endpoints F, weight q := by
  classical
  let E := endpoints F
  let I := F \ E
  have esub : E ⊆ F := Finset.filter_subset _ _
  have isub : I ⊆ F := Finset.sdiff_subset
  have haveChild (q : ℕ) (hq : q ∈ I) : ∃ t ∈ F, Edge F q t := by
    have hqF := isub hq
    have hqP := hqF
    by_contra! empty
    apply (Finset.mem_sdiff.mp hq).2
    exact Finset.mem_filter.mpr ⟨hqF, hqP, fun t edge => empty t edge.2.1 edge⟩
  let child (q : ℕ) := if hq : q ∈ I then Classical.choose (haveChild q hq) else 0
  have child_spec (q : ℕ) (hq : q ∈ I) : child q ∈ F ∧ Edge F q (child q) := by
    simpa only [child, dif_pos hq] using Classical.choose_spec (haveChild q hq)
  have inj : Set.InjOn child I := by
    intro q hq r hr eq
    exact noSharedParent hP h11 bal (child_spec q hq).2 (eq ▸ (child_spec r hr).2)
  have nonnegative (q : ℕ) (hq : q ∈ F) : 0 ≤ weight q := by
    have qp := (hP q hq).1.one_lt
    unfold weight
    exact one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast qp.le))
  have childBudget : (∑ q ∈ I, weight q) ≤ (∑ q ∈ F, weight q)/2 := by
    calc
      (∑ q ∈ I, weight q) ≤ ∑ q ∈ I, weight (child q)/2 :=
        Finset.sum_le_sum (fun q hq => edge_weight hP (child_spec q hq).2)
      _ = (∑ t ∈ I.image child, weight t)/2 := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, Finset.sum_image inj]
      _ ≤ (∑ q ∈ F, weight q)/2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun t ht => by
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
            exact (child_spec q hq).1)
          (fun t ht _ => nonnegative t ht)
  have spread : (∑ q ∈ I, weight q) + (∑ q ∈ E, weight q) = ∑ q ∈ F, weight q :=
    Finset.sum_sdiff esub
  have pointwise : (∑ q ∈ F, 1/(q : ℚ)) ≤ ∑ q ∈ F, weight q := by
    apply Finset.sum_le_sum
    intro q hq
    have qp := (hP q hq).1.one_lt
    have cast : (1 : ℚ) < q := by exact_mod_cast qp
    unfold weight
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  change (∑ q ∈ F, 1/(q : ℚ)) ≤ 2*∑ q ∈ E, weight q
  linarith

theorem half_geom_bound (n : ℕ) : (∑ i ∈ Finset.range n, (1/2 : ℚ)^i) ≤ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_succ, pow_zero]
      rw [← Finset.sum_mul]
      linarith

theorem mersenne_weight {U : Finset ℕ} {L : ℕ} (hL : 3 ≤ L)
    (form : ∀ t ∈ U, ∃ l : ℕ, L ≤ l ∧ t+1 = 2^l) :
    (∑ t ∈ U, weight t) ≤ 8/(3*(2 : ℚ)^L) := by
  classical
  let exponent (t : ℕ) := if ht : t ∈ U then Classical.choose (form t ht) else 0
  have hex (t : ℕ) (ht : t ∈ U) : L ≤ exponent t ∧ t+1 = 2^exponent t := by
    simpa only [exponent, dif_pos ht] using Classical.choose_spec (form t ht)
  let offset (t : ℕ) := exponent t - L
  have decomp (t : ℕ) (ht : t ∈ U) : exponent t = L + offset t := by
    have := (hex t ht).1
    dsimp [offset]
    omega
  have inj : Set.InjOn offset U := by
    intro t ht s hs equal
    have same : exponent t = exponent s := by rw [decomp t ht, decomp s hs, equal]
    have et := (hex t ht).2
    have es := (hex s hs).2
    rw [same, ← es] at et
    omega
  have each (t : ℕ) (ht : t ∈ U) :
      weight t ≤ (4/3)/(2 : ℚ)^L * (1/2 : ℚ)^(offset t) := by
    have big : (8 : ℚ) ≤ 2^exponent t := by
      have low : 3 ≤ exponent t := hL.trans (hex t ht).1
      calc
        (8 : ℚ) = (2 : ℚ)^3 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) low
    have eq : (t : ℚ)+1 = (2 : ℚ)^exponent t := by exact_mod_cast (hex t ht).2
    have w : weight t = 1/((2 : ℚ)^exponent t-2) := by
      unfold weight
      congr 1
      linarith
    have compare : 1/((2 : ℚ)^exponent t-2) ≤ (4/3)/(2 : ℚ)^exponent t := by
      apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
      linarith
    rw [w]
    refine compare.trans_eq ?_
    rw [decomp t ht, pow_add, div_pow, one_pow]
    field_simp
  let I := U.image offset
  let n := I.sup id + 1
  have sub : I ⊆ Finset.range n := by
    intro i hi
    apply Finset.mem_range.mpr
    have le := Finset.le_sup (f := id) hi
    exact Nat.lt_succ_of_le le
  have geo : (∑ i ∈ I, (1/2 : ℚ)^i) ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)).trans
      (half_geom_bound n)
  calc
    (∑ t ∈ U, weight t) ≤ ∑ t ∈ U, (4/3)/(2 : ℚ)^L * (1/2 : ℚ)^(offset t) :=
      Finset.sum_le_sum each
    _ = (4/3)/(2 : ℚ)^L * (∑ i ∈ I, (1/2 : ℚ)^i) := by
      rw [Finset.mul_sum, Finset.sum_image inj]
    _ ≤ 8/(3*(2 : ℚ)^L) := by
      calc
        _ ≤ (4/3)/(2 : ℚ)^L * 2 := mul_le_mul_of_nonneg_left geo (by positivity)
        _ = _ := by ring


-- The first two candidate exponents give multiples of 7 and 3.
theorem mersenne_exponent_lower {m l t : ℕ} (hm : 2 ≤ m) (mod : m % 3 = 1)
    (tBig : 2^(2*m) < t) (prime : t.Prime) (form : t+1 = 2^l) :
    2*m+3 ≤ l := by
  have expBig : 2*m < l := by
    by_contra! small
    have le : 2^l ≤ 2^(2*m) := Nat.pow_le_pow_right (by decide : 0 < 2) small
    omega
  have sixteen : 16 ≤ 2^(2*m) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 2*m by omega)
  by_contra! small
  have eq : l = 2*m+1 ∨ l = 2*m+2 := by omega
  rcases eq with eq | eq
  · have d : 3 ∣ l := by omega
    have seven : 7 ∣ t := by
      simpa [← form] using Nat.pow_sub_one_dvd_pow_sub_one 2 d
    rcases prime.eq_one_or_self_of_dvd 7 seven with bad | bad <;> omega
  · have d : 2 ∣ l := by omega
    have three : 3 ∣ t := by
      simpa [← form] using Nat.pow_sub_one_dvd_pow_sub_one 2 d
    rcases prime.eq_one_or_self_of_dvd 3 three with bad | bad <;> omega

theorem even_index_mod_one {p : ℕ} (prime : p.Prime) (hp : 5 ≤ p) (i : ℕ) :
    p^(2*i) % 3 = 1 := by
  have hpMod : p % 3 = 1 ∨ p % 3 = 2 := by
    have notDvd : ¬3 ∣ p := fun d =>
      (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp d)
    omega
  have sq : p^2 ≡ 1 [MOD 3] := by
    change p^2 % 3 = 1
    rw [pow_two, Nat.mul_mod]
    rcases hpMod with res | res <;> rw [res]
  rw [pow_mul]
  simpa [Nat.ModEq] using sq.pow i

-- The last estimate adapts layer_uses_eleven from the source above.
lemma noFree {m n u R : ℕ} {F : Finset ℕ} (hm : 2 ≤ m)
    (mMod : m % 3 = 1) (hn : 3 ≤ n)
    (hP : ∀ q ∈ F, q.Prime ∧ q ≠ 2) (h11 : 11 ∉ F)
    (step : 2^((2*m)*n)+1 = R*(2^(2*m)+1))
    (bal : R*(∏ q ∈ F,(q+1)) = 2^u*11^0*(∏ q ∈ F,q))
    (cap : 5582618624*(∏ q ∈ F,(q+1)) < 2*2809875635*(∏ q ∈ F,q)) : False := by
  have clean (t) (ht : t ∈ F) (d : 11 ∣ t+1) : False := by
    have dv := d.trans ((dvd_prod_of_mem (fun q => q+1) ht).trans (dvd_mul_left _ R))
    rw [bal,pow_zero,mul_one] at dv
    have p : Nat.Prime 11 := by decide
    rcases p.dvd_mul.mp dv with v|v
    · exact (by decide : ¬ 11 ∣ 2) (p.dvd_of_dvd_pow v)
    obtain ⟨q,hq,tq⟩ := (p.prime.dvd_finsetProd_iff _).mp v
    exact h11 ((Nat.prime_dvd_prime_iff_eq p (hP q hq).1).mp tq ▸ hq)
  let B := (2 : ℚ)^(2*m)
  have B4 : 4 ≤ B :=
    pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (show 2 ≤ 2*m by omega)
  have hD : (R:ℚ) = (B^n+1)/(B+1) := by
    apply (eq_div_iff (by positivity : B+1 ≠ 0)).mpr
    unfold B
    rw [← pow_mul]
    exact_mod_cast step.symm
  have rp : (0:ℚ) < R := by rw [hD]; positivity
  have fp : 0 < ∏ q ∈ F, (q : ℚ) := prod_pos fun q h => by exact_mod_cast (hP q h).1.pos
  have ratioEq := ratio_quotient (F := F) (fun q h => (hP q h).1.pos)
  have hu : ratio F = (2:ℚ)^u/R := by
    rw [ratioEq]
    apply (div_eq_div_iff fp.ne' rp.ne').mpr
    rw [mul_comm]
    rw [pow_zero,mul_one] at bal
    have d := congrArg (fun z : ℕ => (z : ℚ)) bal
    push_cast at d
    exact d
  have oneR : 1 ≤ ratio F :=
    one_le_prod (fun q _ => le_add_of_nonneg_right (by positivity))
  have twoR : ratio F < 2 := by
    rw [ratioEq]
    apply (div_lt_iff₀ fp).mpr
    have c : (∏ q ∈ F,(q+1)) < 2*(∏ q ∈ F,q) := by
      linarith only [cap,Nat.zero_le (∏ q ∈ F,q)]
    have t := (Nat.cast_lt (α := ℚ)).mpr c
    push_cast at t
    exact t
  have estimates := clean_ratio_estimate rfl B4 hn hD hu oneR twoR
  have large (q : ℕ) (qF : q ∈ F) : 2^(2*m) < q := by
    by_contra! small
    have cast : (q : ℚ) ≤ B := by
      change (q : ℚ) ≤ (2 : ℚ)^(2*m)
      exact_mod_cast small
    have qpos : (0 : ℚ) < q := by exact_mod_cast (hP q qF).1.pos
    have inv : 1/B ≤ 1/(q : ℚ) := by
      apply (div_le_div_iff₀ (by positivity) qpos).mpr
      simpa only [one_mul] using cast
    linarith [ratio_factor_le qF, estimates.1]
  classical
  have leaves (t : ℕ) (ht : t ∈ endpoints F) :
      ∃ l : ℕ, 2*m+3 ≤ l ∧ t+1 = 2^l := by
    obtain ⟨tF, endpoint⟩ := Finset.mem_filter.mp ht
    rcases terminalType hP bal endpoint with dvd | mer
    · exact (clean t tF dvd).elim
    · obtain ⟨l, hl⟩ := mem_mersenneMembers mer
      exact ⟨l, mersenne_exponent_lower hm mMod (large t tF) (hP t endpoint.1).1 hl, hl⟩
  have tooSmall : (∑ q ∈ F, 1/(q : ℚ)) ≤ 2/(3*B) := by
    calc
      (∑ q ∈ F, 1/(q : ℚ)) ≤
          2*∑ q ∈ endpoints F, weight q :=
        region_weight hP h11 bal
      _ ≤ 2*(8/(3*(2 : ℚ)^(2*m+3))) :=
        mul_le_mul_of_nonneg_left (mersenne_weight (by omega) leaves) (by norm_num)
      _ = 2/(3*B) := by
        rw [pow_add]
        change (2 : ℚ)*(8/(3*(B*2^3))) = 2/(3*B)
        norm_num
        ring
  exact (not_lt_of_ge ((ratio_complement_le_sum _).trans tooSmall)) estimates.2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma shiftGap {w t b : ℕ} (hb0 : 0 < b) (lo : 8192*2^w ≤ 8193*11^b*2^t)
    (hi : 1000*11^b*2^t < 1007*2^w) : 616 ≤ b := by
  by_contra! hb
  have table : ∀ i : Fin 616, 0 < i.val →
      1007*2^((8193*11^i.val : ℕ).log2) ≤ 8192*1000*11^i.val := by decide +kernel
  have m : 2^t ≤ 2^w := by
    have v := Nat.mul_le_mul_right (2^t) (show 11 ≤ 11^b from
      Nat.pow_le_pow_right (by decide : 0 < 11) (show 1 ≤ b from hb0))
    linarith only [hi,v,Nat.zero_le (2^t)]
  have split : 2^w = 2^(w-t)*2^t := by
    rw [← pow_add,Nat.sub_add_cancel ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp m)]
  rw [split,← mul_assoc] at lo
  have l : 2^(13+(w-t)) ≤ 8193*11^b := by
    rw [pow_add]
    exact le_of_mul_le_mul_right lo (show 0 < 2^t by positivity)
  have est := (Nat.mul_le_mul_left 1007 (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.le_log2 (by positivity)).mpr l))).trans (table ⟨b,hb⟩ hb0)
  change 1007*2^(13+(w-t)) ≤ 8192*1000*11^b at est
  rw [pow_add,show 2^13 = (8192:ℕ) by decide] at est
  rw [split] at hi
  linarith only [hi,Nat.mul_le_mul_right (2^t) est]

lemma rangeShift {w v R u b x y : ℕ} (large : 8192 ≤ 2^v)
    (step : 2^w*2^v+1 = R*(2^v+1)) (yp : 0 < y) (grow : y ≤ x)
    (bal : R*x = 2^u*11^b*y) (cap : 5582618624*x < 2*2809875635*y) (pos : 0 < b) :
    616 ≤ b := by
  have up : R ≤ 2^w := by
    apply le_of_mul_le_mul_right _ (show 0 < 2^v+1 by positivity)
    linarith only [step,Nat.one_le_pow w 2 (by decide : 0 < 2)]
  have low : 8192*2^w ≤ 8193*R := by
    apply le_of_mul_le_mul_right _ (show 0 < 2^v+1 by positivity)
    linarith only [step,Nat.mul_le_mul_left (2^w) large]
  apply shiftGap (w := w) (t := u) pos
  · apply le_of_mul_le_mul_right _ yp
    have inc := Nat.mul_le_mul low grow
    linarith only [inc,bal]
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le y)
    have z := Nat.mul_lt_mul_of_pos_left cap (show 0 < 2^w by positivity)
    linarith only [z,bal,Nat.mul_le_mul_right x up,Nat.zero_le (2^w*y)]

/-- Split a multiplicative balance at any factor R of its seed. A prime
dividing R can be cancelled by moving its successor into the seed. -/
lemma cut {U V S R : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
    (E : R*S*(∏ q ∈ P, (q+1)) = 2^U*11^V*(∏ q ∈ P, q)) :
    ∃ F ⊆ P, ∃ u ≤ U, ∃ b ≤ V, R*(∏ q ∈ F, (q+1)) = 2^u*11^b*(∏ q ∈ F, q) := by
  induction P using Finset.strongInductionOn generalizing R with
  | _ P ih =>
    by_cases h : ∃ q ∈ P, q ∣ R
    · obtain ⟨q,hq,t,ht⟩ := h
      have prime := hP q hq
      have hq' : q ∉ P.erase q := notMem_erase _ _
      have eq : (t*(q+1))*S*(∏ r ∈ P.erase q, (r+1)) = 2^U*11^V*(∏ r ∈ P.erase q, r) := by
        apply Nat.eq_of_mul_eq_mul_left prime.pos
        rw [ht,← mul_prod_erase P (fun r => r+1) hq,← mul_prod_erase P (fun r => r) hq] at E
        simpa only [mul_assoc,mul_left_comm,mul_comm] using E
      obtain ⟨F,hF,u,hu,b,hb,hcut⟩ :=
        ih (P.erase q) (erase_ssubset hq) (fun r hr => hP _ (mem_of_mem_erase hr)) eq
      have fresh : q ∉ F := fun m => hq' (hF m)
      refine ⟨insert q F, insert_subset hq (hF.trans (erase_subset _ _)),u,hu,b,hb,?_⟩
      rw [prod_insert fresh,prod_insert fresh,ht]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using congrArg (q * ·) hcut
    · have co : R.Coprime (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
        ((hP q hq).coprime_iff_not_dvd.mpr (fun hqR => h ⟨q,hq,hqR⟩)).symm
      have dv : R ∣ 2^U*11^V := by
        apply co.dvd_of_dvd_mul_right
        rw [← E]
        exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
      obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dv
      obtain ⟨u,hu,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
      obtain ⟨b,hb,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp hy
      exact ⟨∅,empty_subset _,u,hu,b,hb,by simp⟩

lemma uncouple {R S U V u b : ℕ} {P F : Finset ℕ} (hp : ∀ q ∈ P, Nat.Prime q)
    (hF : F ⊆ P) (hu : u ≤ U) (hb : b ≤ V)
    (eq : R*(∏ q ∈ F,(q+1)) = 2^u*11^b*(∏ q ∈ F,q))
    (E : R*S*(∏ q ∈ P, (q+1)) = 2^U*11^V*(∏ q ∈ P,q)) :
    S*(∏ q ∈ P \ F, (q+1)) = 2^(U-u)*11^(V-b)*(∏ q ∈ P \ F,q) := by
  have p : 0 < ∏ q ∈ F, q := prod_pos fun q hq => (hp q (hF hq)).pos
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^u*11^b*(∏ q ∈ F,q) by positivity)
  rw [← prod_sdiff hF (f := fun q => q+1),← prod_sdiff hF (f := fun q => q)] at E
  calc
    _ = R*S*((∏ q ∈ P \ F,(q+1))*(∏ q ∈ F,(q+1))) := by rw [← eq]; ring
    _ = _ := E
    _ = _ := by
      rw [show 2^U = 2^u*2^(U-u) by rw [← pow_add,Nat.add_sub_of_le hu],
        show 11^V = 11^b*11^(V-b) by rw [← pow_add,Nat.add_sub_of_le hb]]
      ring

lemma costBound {P C : Finset ℕ} (hp : ∀ q ∈ P, Nat.Prime q) (R : ℕ → ℕ)
    {L : Finset ℕ} {U V S c : ℕ}
    (pay : ∀ p ∈ L, ∀ F ⊆ P, Disjoint C F → ∀ u b : ℕ,
      R p*(∏ q ∈ F,(q+1)) = 2^u*11^b*(∏ q ∈ F,q) → c ≤ b)
    (E : (∏ p ∈ L,R p)*S*(∏ q ∈ P,(q+1)) = 2^U*11^V*(∏ q ∈ P,q)) :
    c*L.card ≤ V + c*(C ∩ P).card := by
  induction L using Finset.induction_on generalizing P U V with
  | empty => simp
  | @insert p L fresh ih =>
    rw [prod_insert fresh,mul_assoc (R p)] at E
    obtain ⟨F,hF,u,hu,b,hb,h⟩ := cut hp E
    have eq := uncouple hp hF hu hb h E
    have sub : P \ F ⊆ P := sdiff_subset
    have v := ih (P := P \ F) (fun q m => hp q (sub m))
      (fun r hr X hx => pay r (mem_insert_of_mem hr) X (hx.trans sub)) eq
    rw [card_insert_of_notMem fresh,mul_add,mul_one]
    have inc : C ∩ (P \ F) ⊆ C ∩ P := inter_subset_inter (Subset.refl _) sub
    by_cases dis : Disjoint C F
    · have cost := pay p (mem_insert_self _ _) F hF dis u b h
      have mono := Nat.mul_le_mul_left c (card_le_card inc)
      omega
    · obtain ⟨q,hc,hq⟩ := not_disjoint_iff.mp dis
      have strict : C ∩ (P \ F) ⊂ C ∩ P :=
        ⟨inc,fun rev => (mem_sdiff.mp (mem_inter.mp (rev (mem_inter.mpr ⟨hc,hF hq⟩))).2).2 hq⟩
      have mono := Nat.mul_le_mul_left c (Nat.succ_le_of_lt (card_lt_card strict))
      rw [Nat.mul_succ] at mono
      omega

lemma subsetRatio {P F : Finset ℕ} {a e : ℕ} (hp : ∀ q ∈ P, Nat.Prime q)
    (bal : (2^a+1)*(1+11^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*11^e*(∏ q ∈ P, q))
    (sub : F ⊆ P) :
    (1+11^e)*(∏ q ∈ F, (q+1)) < 2*11^e*(∏ q ∈ F, q) := by
  have pos : 0 < ∏ q ∈ P \ F, q :=
    prod_pos fun q hq => (hp _ (mem_sdiff.mp hq).1).pos
  have grow : (∏ q ∈ P \ F, q) ≤ ∏ q ∈ P \ F, (q+1) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  rw [← prod_sdiff sub (f := fun q => q+1),← prod_sdiff sub (f := fun q => q),pow_succ] at bal
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^a*(∏ q ∈ P \ F,q)))
  calc
    _ = 2^a*(1+11^e)*((∏ q ∈ P \ F,q)*(∏ q ∈ F,(q+1))) := by ring
    _ < (2^a+1)*(1+11^e)*((∏ q ∈ P \ F, (q+1))*(∏ q ∈ F,(q+1))) := by
      have h₁ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (2^a))
        (show 0 < 1+11^e by positivity)
      apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h₁ (Nat.mul_pos pos
        (prod_pos fun q _ => Nat.succ_pos q)))
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ grow)
    _ = _ := by rw [bal]; ring

lemma thirtyOne {F : Finset ℕ} {R u b : ℕ} (hp : ∀ q ∈ F, Nat.Prime q)
    (E : R*(∏ q ∈ F,(q+1)) = 2^u*11^b*(∏ q ∈ F,q)) (m : 61 ∈ F) : 31 ∈ F := by
  have p : Nat.Prime 31 := by decide
  have d : 31 ∣ 2^u*11^b*(∏ q ∈ F,q) := by
    rw [← E]
    exact (show 31 ∣ 61+1 by decide).trans ((dvd_prod_of_mem (fun q => q+1) m).trans
      (dvd_mul_left _ _))
  rcases p.dvd_mul.mp d with h|h
  · rcases p.dvd_mul.mp h with t|t
    · exact ((by decide : ¬ 31 ∣ 2) (p.dvd_of_dvd_pow t)).elim
    · exact ((by decide : ¬ 31 ∣ 11) (p.dvd_of_dvd_pow t)).elim
  obtain ⟨q,hq,t⟩ := (p.prime.dvd_finsetProd_iff _).mp h
  exact (Nat.prime_dvd_prime_iff_eq p (hp q hq)).mp t ▸ hq

-- As in the merged parent by @e-zl.
lemma indexLayer {a p : ℕ} (ha : a % 4 = 2) (dv : p ∣ a/2) :
    2^(2*p)+1 ∣ 2^a+1 ∧ 5 ∣ 2^(2*p)+1 := by
  obtain ⟨k,hk⟩ := dv
  have odd : Odd (p*k) := ⟨a/4,by omega⟩
  obtain ⟨po,ko⟩ := Nat.odd_mul.mp odd
  have he : a = (2*p)*k := by rw [Nat.mul_assoc,← hk]; omega
  constructor
  · simpa only [he,pow_mul,one_pow] using ko.nat_add_dvd_pow_add_pow (2^(2*p)) 1
  · rw [pow_mul,show (5:ℕ) = 2^2+1 by decide]
    simpa only [one_pow] using po.nat_add_dvd_pow_add_pow (2^2) 1

/-- Every quotient whose starting index is 1 modulo 3 consumes at least
616 factors of eleven if it avoids the eight distinguished primes. -/
lemma layerPayment {P F : Finset ℕ} {a e u b m n R : ℕ}
    (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (h11 : 11 ∉ P)
    (bal : (2^a+1)*(1+11^e)*(∏ q ∈ P,(q+1)) = 2^(a+1)*11^e*(∏ q ∈ P,q))
    (forced : ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P)
    (sub : F ⊆ P) (avoid : Disjoint ({3,5,7,31,43,61,127,241} : Finset ℕ) F)
    (hm : 7 ≤ m) (cong : m%3=1) (hn : 3 ≤ n)
    (step : 2^((2*m)*n)+1 = R*(2^(2*m)+1))
    (E : R*(∏ q ∈ F,(q+1)) = 2^u*11^b*(∏ q ∈ F,q)) : 616 ≤ b := by
  have r := subsetRatio (fun q hq => (hp q hq).1) bal (union_subset forced sub)
  rw [prod_union avoid,prod_union avoid] at r
  let C : Finset ℕ := {3,5,7,31,43,61,127,241}
  have c : (∏ q ∈ C, (q+1)) = 5582618624*93 := by decide
  have d : (∏ q ∈ C, q) = 2809875635*93 := by decide
  rw [c,d] at r
  have cap : 5582618624*(∏ q ∈ F,(q+1)) < 2*2809875635*(∏ q ∈ F,q) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (93*11^e))
    linarith only [r,Nat.zero_le (∏ q ∈ F,(q+1))]
  have pos : 0 < b := by
    by_contra! h
    rw [show b=0 by omega] at E
    exact noFree (by omega : 2 ≤ m) cong hn (fun q h => hp q (sub h))
      (fun h => h11 (sub h)) step E cap
  have big : 8192 ≤ 2^(2*m) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 13 ≤ 2*m by omega)
  have grow : (∏ q ∈ F,q) ≤ ∏ q ∈ F,(q+1) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  refine rangeShift (w := 2*m*(n-1)) big ?_
    (prod_pos fun q h => (hp q (sub h)).1.pos) grow E cap pos
  rw [← pow_add,← Nat.mul_succ,show (n-1).succ = n by omega]
  exact step

/-- A bound on any family of disjoint quotient layers, without a
restriction to powers of a single prime. -/
theorem countBlocks {a e : ℕ} {P L : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ q ∈ P, Nat.Prime q ∧ q ≠ 2)
    (h11 : 11 ∉ P) (forced : ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P)
    (bal : (2^a+1)*(1+11^e)*(∏ q ∈ P,(q+1)) = 2^(a+1)*11^e*(∏ q ∈ P,q))
    (R : ℕ → ℕ)
    (layers : ∀ i ∈ L, ∃ m n : ℕ, 7 ≤ m ∧ m%3=1 ∧ 3 ≤ n ∧
      2^((2*m)*n)+1 = R i*(2^(2*m)+1))
    (joint : 5*(∏ i ∈ L, R i) ∣ 2^a+1) : L.card ≤ 5 + e/616 := by
  obtain ⟨s,hv⟩ := joint
  rw [mul_assoc] at hv
  have h3 : 3 ∈ P := forced (by decide)
  have h5 : 5 ∈ P := forced (by decide)
  have three : 3 ≤ a+1 := by omega
  let T := (P.erase 3).erase 5
  have sub : T ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
  have h5' : 5 ∈ P.erase 3 := mem_erase.mpr ⟨by decide,h5⟩
  have eq : (∏ p ∈ L, R p) * (s*(1+11^e)) * (∏ q ∈ T,(q+1)) =
      2^(a+1-3)*11^e*(∏ q ∈ T,q) := by
    have E := bal
    rw [← mul_prod_erase P (fun q => q+1) h3,← mul_prod_erase P (fun q => q) h3,
      ← mul_prod_erase _ (fun q => q+1) h5',← mul_prod_erase _ (fun q => q) h5',hv,
      show 2^(a+1)=2^(a+1-3)*2^3 by rw [← pow_add,Nat.sub_add_cancel three]] at E
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<120)
    unfold T
    convert E using 1 <;> ring
  let C : Finset ℕ := {7,31,43,127,241}
  have pay : ∀ p ∈ L, ∀ F ⊆ T, Disjoint C F → ∀ u b : ℕ,
      R p*(∏ q ∈ F,(q+1)) = 2^u*11^b*(∏ q ∈ F,q) → 616 ≤ b := by
    intro p m F hF dis u b E
    have avoid : Disjoint ({3,5,7,31,43,61,127,241} : Finset ℕ) F := by
      have same : ({3,5,7,31,43,61,127,241} : Finset ℕ) = insert 3 (insert 5 (insert 61 C)) :=
        by decide
      rw [same,disjoint_insert_left,disjoint_insert_left,disjoint_insert_left]
      refine ⟨fun h => notMem_erase _ _ (mem_of_mem_erase (hF h)),
        fun h => notMem_erase _ _ (hF h),fun h => ?_,dis⟩
      exact disjoint_left.mp dis (show 31 ∈ C by decide)
        (thirtyOne (fun q t => (hP q (sub (hF t))).1) E h)
    obtain ⟨k,n,large,cong,hn,step⟩ := layers p m
    exact layerPayment hP h11 bal forced (hF.trans sub) avoid large cong hn step E
  have count := costBound (fun q h => (hP q (sub h)).1) R pay eq
  have cap : (C ∩ T).card ≤ 5 :=
    (card_le_card inter_subset_left).trans (show C.card ≤ 5 by decide)
  omega

/-- Pair factors congruent to two modulo three. Each unpaired factor
congruent to one forms a full block by itself. -/
lemma groupFactors (l : List ℕ) (h : ∀ p ∈ l, 5 ≤ p ∧ p%3 ≠ 0 ∧ Odd p) :
    ∃ (T : List ℕ) (r : ℕ), T.prod*r = l.prod ∧
      (∀ n ∈ T, 7 ≤ n ∧ n%3=1 ∧ Odd n) ∧ (r=1 ∨ 5 ≤ r ∧ r%3=2 ∧ Odd r) ∧
      l.length + (l.filter fun p => p%3=1).length =
        2*T.length + (if r=1 then 0 else 1) := by
  induction l with
  | nil => exact ⟨[],1,by simp⟩
  | cons p l ih =>
    obtain ⟨pl,p3,po⟩ := h p (by simp)
    obtain ⟨T,r,eq,good,last,len⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    by_cases pos : p%3 = 1
    · refine ⟨p::T,r,by rw [List.prod_cons,mul_assoc,eq,List.prod_cons],?_,last,?_⟩
      · intro n m
        rcases List.mem_cons.mp m with rfl|t
        · exact ⟨by omega,pos,po⟩
        · exact good n t
      · simp only [List.length_cons,List.filter_cons,decide_eq_true_eq,pos,if_true]
        omega
    have neg : p%3 = 2 := by omega
    rcases last with rfl|⟨rl,r3,ro⟩
    · refine ⟨T,p,?_,good,Or.inr ⟨pl,neg,po⟩,?_⟩
      · rw [mul_one] at eq
        rw [eq,List.prod_cons,mul_comm]
      · simp [neg,show p ≠ 1 by omega] at len ⊢
        omega
    · refine ⟨(p*r)::T,1,?_,?_,Or.inl rfl,?_⟩
      · rw [mul_one,List.prod_cons,List.prod_cons,← eq]
        ac_rfl
      · intro n m
        rcases List.mem_cons.mp m with rfl|t
        · exact ⟨(show 7 ≤ 5*5 by decide).trans (Nat.mul_le_mul pl rl),
            by rw [Nat.mul_mod,neg,r3],po.mul ro⟩
        · exact good n t
      · simp [neg,show r ≠ 1 by omega] at len ⊢
        omega

lemma listQuotients (m : ℕ) (hm : 7 ≤ m) (cong : m%3=1)
    (T : List ℕ) (good : ∀ n ∈ T, 7 ≤ n ∧ n%3=1 ∧ Odd n) :
    ∃ R : ℕ → ℕ, 2^(2*(m*T.prod))+1 = (∏ i ∈ range T.length,R i)*(2^(2*m)+1) ∧
      ∀ i ∈ range T.length, ∃ k n : ℕ, 7 ≤ k ∧ k%3=1 ∧ 3 ≤ n ∧
        2^((2*k)*n)+1 = R i*(2^(2*k)+1) := by
  induction T generalizing m with
  | nil => exact ⟨fun _ => 1,by simp⟩
  | cons n T ih =>
    obtain ⟨hn,n3,no⟩ := good n (by simp)
    have cm : (m*n)%3 = 1 := by rw [Nat.mul_mod,cong,n3]
    obtain ⟨R,prod,steps⟩ := ih (m*n)
      ((show 7 ≤ 7*7 by decide).trans (Nat.mul_le_mul hm hn)) cm
      (fun q hq => good q (List.mem_cons_of_mem _ hq))
    have dv : 2^(2*m)+1 ∣ 2^((2*m)*n)+1 := by
      rw [pow_mul 2 (2*m) n]
      simpa only [one_pow] using no.nat_add_dvd_pow_add_pow (2^(2*m)) 1
    obtain ⟨r,hr⟩ := dv
    let R' := fun i => if i = T.length then r else R i
    refine ⟨R',?_,?_⟩
    · have same : (∏ i ∈ range T.length,R' i) = ∏ i ∈ range T.length,R i :=
        prod_congr rfl fun i h => if_neg (mem_range.mp h).ne
      rw [List.prod_cons,← mul_assoc m,prod,List.length_cons,prod_range_succ,
        same,show R' T.length = r by simp [R'],← mul_assoc 2 m n,hr]
      ac_rfl
    · intro i hi
      rw [List.length_cons,mem_range] at hi
      by_cases eq : i = T.length
      · refine ⟨m,n,hm,cong,by omega,?_⟩
        rw [hr,show R' i = r by simp [R',eq],mul_comm]
      · rw [show R' i = R i from if_neg eq]
        exact steps i (mem_range.mpr (by omega))

/-- Bound the prime factors with multiplicity. A factor in residue
class one modulo three is counted twice. -/
theorem weightedMultiplicity {a e : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ q ∈ P, Nat.Prime q ∧ q ≠ 2) (h11 : 11 ∉ P)
    (ex : 13 ∉ P) (forced : ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P)
    (bal : (2^a+1)*(1+11^e)*(∏ q ∈ P,(q+1)) = 2^(a+1)*11^e*(∏ q ∈ P,q)) :
    (a/2).primeFactorsList.length +
      ((a/2).primeFactorsList.filter fun p => p%3=1).length ≤ 13 + 2*(e/616) := by
  have n3 : ¬ 3 ∣ a/2 := by
    intro d
    have p13 : Nat.Prime 13 := by decide
    have y : 13 ∣ 2^(a+1)*11^e*(∏ q ∈ P,q) := by
      rw [← bal]
      exact (show 13 ∣ 2^(2*3)+1 by decide).trans ((indexLayer ha d).1.trans
        ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
    exact ex (forcedMember hP p13 (by decide) (by decide) y)
  have shape (p) (h : p ∈ (a/2).primeFactorsList) : 5 ≤ p ∧ p%3 ≠ 0 ∧ Odd p := by
    have dv := Nat.dvd_of_mem_primeFactorsList h
    have pr := Nat.prime_of_mem_primeFactorsList h
    have n2 : p ≠ 2 := by rintro rfl; omega
    have t : p%3 ≠ 0 := fun q => n3 ((Nat.dvd_of_mod_eq_zero q).trans dv)
    have po := pr.odd_of_ne_two n2
    exact ⟨by have := pr.two_le; obtain ⟨k,hk⟩ := po; omega,t,po⟩
  obtain ⟨T,r,eq,good,_,len⟩ := groupFactors _ shape
  have cap : T.length ≤ 6+e/616 := by
    cases T with
    | nil => simp
    | cons m L =>
      obtain ⟨hm,cong,_⟩ := good m (by simp)
      obtain ⟨R,prod,steps⟩ := listQuotients m hm cong L
        (fun q hq => good q (List.mem_cons_of_mem _ hq))
      rw [List.prod_cons,Nat.prod_primeFactorsList (by omega : a/2 ≠ 0)] at eq
      have dv : m*L.prod ∣ a/2 := ⟨r,eq.symm⟩
      have base : 5 ∣ 2^(2*m)+1 :=
        (indexLayer ha ((dvd_mul_right m L.prod).trans dv)).2
      have joint : 5*(∏ i ∈ range L.length,R i) ∣ 2^a+1 := by
        apply dvd_trans _ (indexLayer ha dv).1
        rw [prod,mul_comm 5]
        exact mul_dvd_mul (dvd_refl _) base
      have h := countBlocks ha hP h11 forced bal R steps joint
      rw [card_range] at h
      rw [List.length_cons]
      omega
  split at len <;> omega

end Erdos1052BlockCost

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R2.H2 := by
  intro e _ _ p prime
  let L := 14 + 2*(e/616)
  refine ⟨3,L,by unfold L; omega,?_⟩
  intro a P _ ha hP h11 forced ex bal b dv
  have bound := Erdos1052BlockCost.weightedMultiplicity ha hP h11 ex forced bal
  have le := ((Nat.replicate_subperm_primeFactorsList_iff prime
    (by omega : a/2 ≠ 0)).mpr dv).length_le
  rw [List.length_replicate] at le
  have low : L ≤ (b+1)*L := by rw [Nat.add_mul,one_mul]; omega
  unfold L at low le
  omega
