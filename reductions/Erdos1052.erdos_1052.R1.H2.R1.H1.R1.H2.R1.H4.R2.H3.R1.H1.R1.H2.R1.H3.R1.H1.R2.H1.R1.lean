import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R2
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R1.H2.R1.H3.R1.H1.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R1.H2.R1.H3.R1.H1.R2.H1
-- Credit: @winsid96

/-!
# Isolate a single index in the repeated-eleven case

For each prime p dividing a/2, split off the seed (4^p+1)/5. Whenever
a prime of the current set divides that seed, cancel it and move its
successor into the seed. The terminal value is a divisor of a product
of powers of two and eleven. This gives an exact local equation on
the consumed primes, independent of the original a, e and P.

If 4^p is at least 11^e, the forced primes give strict bounds on the
dyadic denominator. When the consumed primes avoid the entire forced
set the local exponent b of eleven must be at least 550. The remaining
questions ask for bounds on p at each fixed b for these local equations.
-/


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1

open Finset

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

lemma normalizeCut {P : Finset ℕ} {a e p : ℕ} (hp : ∀ q ∈ P, Nat.Prime q)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P)
    (bal : (2^a+1)*(1+11^e)*(∏ q ∈ P,(q+1)) = 2^(a+1)*11^e*(∏ q ∈ P,q))
    (three : 3 ≤ a+1) (dv : 2^(2*p)+1 ∣ 2^a+1) (base : 5 ∣ 2^(2*p)+1) :
    ∃ F ⊆ P, 3 ∉ F ∧ 5 ∉ F ∧ ∃ u : ℕ, ∃ b ≤ e,
      (2^(2*p)+1)*(∏ q ∈ F,(q+1)) = 5*(2^u*11^b)*(∏ q ∈ F,q) := by
  let T := (P.erase 3).erase 5
  have sub : T ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
  have h5' : 5 ∈ P.erase 3 := mem_erase.mpr ⟨by decide,h5⟩
  obtain ⟨r,hr⟩ := base
  obtain ⟨s,hs⟩ := dv
  have eq : r * (s*(1+11^e)) * (∏ q ∈ T,(q+1)) =
      2^(a+1-3)*11^e*(∏ q ∈ T,q) := by
    rw [← mul_prod_erase P (fun q => q+1) h3,← mul_prod_erase P (fun q => q) h3,
      ← mul_prod_erase _ (fun q => q+1) h5',← mul_prod_erase _ (fun q => q) h5',hs,hr,
      show 2^(a+1)=2^(a+1-3)*2^3 by rw [← pow_add,Nat.sub_add_cancel three]] at bal
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<120)
    unfold T
    convert bal using 1 <;> ring
  obtain ⟨F,hF,u,_,b,hb,c⟩ := cut (fun q hq => hp q (sub hq)) eq
  refine ⟨F,hF.trans sub,fun m => notMem_erase _ _ (mem_of_mem_erase (hF m)),
    fun m => notMem_erase _ _ (hF m),u,b,hb,?_⟩
  rw [hr,mul_assoc,c,mul_assoc 5]

lemma coreCap {P F : Finset ℕ} {a e : ℕ} (hp : ∀ q ∈ P, Nat.Prime q)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P)
    (bal : (2^a+1)*(1+11^e)*(∏ q ∈ P,(q+1)) = 2^(a+1)*11^e*(∏ q ∈ P,q))
    (sub : F ⊆ P) (f3 : 3 ∉ F) (f5 : 5 ∉ F) :
    4*(1+11^e)*(∏ q ∈ F,(q+1)) < 5*11^e*(∏ q ∈ F,q) := by
  have t := subsetRatio hp bal (insert_subset h3 (insert_subset h5 sub))
  have h : 3 ∉ insert 5 F := by simp [f3]
  rw [prod_insert h,prod_insert f5,prod_insert h,prod_insert f5] at t
  linarith only [t]

lemma windows {P F : Finset ℕ} {a e p u b : ℕ} (hp : ∀ q ∈ P, Nat.Prime q)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P)
    (bal : (2^a+1)*(1+11^e)*(∏ q ∈ P,(q+1)) = 2^(a+1)*11^e*(∏ q ∈ P,q))
    (sub : F ⊆ P) (f3 : 3 ∉ F) (f5 : 5 ∉ F)
    (E : (2^(2*p)+1)*(∏ q ∈ F,(q+1)) = 5*(2^u*11^b)*(∏ q ∈ F,q))
    (big : 11^e ≤ 2^(2*p)) :
    ∃ k, k + u = 2*p ∧ 4*11^b < 2^k ∧ 2^k < 5*11^b ∧
      (7 ∈ F → 8*2^k < 35*11^b) ∧ (7 ∉ F → 32*11^b < 7*2^k) := by
  let x := ∏ q ∈ F,(q+1)
  let y := ∏ q ∈ F,q
  let K := 2^(2*p)
  let v := 11^b
  have yp : 0 < y := prod_pos fun q hq => (hp _ (sub hq)).pos
  have le : y ≤ x := prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  have eq : (K+1)*x = 5*(2^u*v)*y := E
  have scaled (s t : ℕ) (h : s*(1+11^e)*x < t*11^e*y) :
      5*s*(2^u*v) < t*K := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (y*(1+11^e)))
    calc
      _ = (s*(1+11^e)*x)*(K+1) := by
        rw [show 5*s*(2^u*v)*(y*(1+11^e)) = (5*(2^u*v)*y)*(s*(1+11^e)) by ring,
          ← eq]
        ring
      _ < (t*11^e*y)*(K+1) := Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos _)
      _ ≤ _ := by
        have h' := Nat.mul_le_mul_left (t*y) (show 11^e ≤ K from big)
        linarith only [h']
  have hi := scaled 4 5 (coreCap hp h3 h5 bal sub f3 f5)
  have small : 2^u ≤ K := by
    have vp : 1 ≤ v := Nat.one_le_pow _ _ (by decide : 0 < 11)
    have vv := Nat.mul_le_mul_left (2^u) vp
    linarith only [vv,hi]
  have leu : u ≤ 2*p := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp small
  let k := 2*p-u
  have ku : k+u = 2*p := Nat.sub_add_cancel leu
  have split : K = 2^k * 2^u := by rw [← pow_add,ku]
  have scale (s t : ℕ) (pos : 0 < s) (h : s*y ≤ t*x) : s*2^k < t*5*v := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^u*y))
    have h₁ := Nat.mul_le_mul_left (K+1) h
    have h₂ := congrArg (t * ·) eq
    rw [split] at h₁ h₂
    have := Nat.mul_pos pos yp
    linarith only [h₁,h₂,this]
  refine ⟨k,ku,?_,?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^u))
    rw [split] at hi
    unfold v at hi
    linarith only [hi]
  · simpa only [one_mul,v] using scale 1 1 (by decide) (by simpa only [one_mul] using le)
  · intro m
    have h : 8*y ≤ 7*x := by
      unfold y x
      rw [← mul_prod_erase F (fun q => q) m,← mul_prod_erase F (fun q => q+1) m]
      have h' : (∏ q ∈ F.erase 7, q) ≤ ∏ q ∈ F.erase 7, (q+1) :=
        prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
      linarith only [h']
    exact scale 8 7 (by decide) h
  · intro m
    have cap := coreCap hp h3 h5 bal (insert_subset h7 sub)
      (by simp [f3]) (by simp [f5])
    rw [prod_insert m,prod_insert m] at cap
    have hh := scaled 32 35 (by unfold x y; linarith only [cap])
    rw [split] at hh
    unfold v at hh
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^u))
    linarith only [hh]

/-- Small local exponents. For each b, powers of two cannot lie strictly
between consecutive powers. All comparisons here are exact integers. -/
lemma exponentWindows {b k : ℕ} (lo : 4*11^b < 2^k) (hi : 2^k < 5*11^b) :
    (8*2^k < 35*11^b → b = 2 ∨ 13 ≤ b) ∧
    (32*11^b < 7*2^k → b = 6 ∨ 19 ≤ b) := by
  by_cases big : 19 ≤ b
  · exact ⟨fun _ => Or.inr (by omega),fun _ => Or.inr big⟩
  have hk : k < 65 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    apply hi.trans_le
    exact (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by decide : 0 < 11)
      (show b ≤ 18 by omega))).trans (by decide)
  have table : ∀ i : Fin 19, ∀ j : Fin 65,
      4*11^i.val < 2^j.val → 2^j.val < 5*11^i.val →
      (8*2^j.val < 35*11^i.val → i.val = 2 ∨ 13 ≤ i.val) ∧
      (32*11^i.val < 7*2^j.val → i.val = 6 ∨ 19 ≤ i.val) := by decide +kernel
  exact table ⟨b,by omega⟩ ⟨k,hk⟩ lo hi

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8000 in
lemma dyadicGap {k b : ℕ} (lo : 2^k < 5*11^b) (hi : 5000*11^b < 1007*2^k) :
    550 ≤ b := by
  by_contra! hb
  have table : ∀ i : Fin 550,
      1007*2^((5*11^i.val : ℕ).log2) ≤ 5000*11^i.val := by decide +kernel
  have h : k ≤ (5*11^b : ℕ).log2 := (Nat.le_log2 (by positivity)).mpr lo.le
  exact hi.not_ge ((Nat.mul_le_mul_left 1007
    (Nat.pow_le_pow_right (by decide : 0 < 2) h)).trans (table ⟨b,hb⟩))

lemma tailCost {P F : Finset ℕ} {a e p u b : ℕ} (hp : ∀ q ∈ P, Nat.Prime q)
    (bal : (2^a+1)*(1+11^e)*(∏ q ∈ P,(q+1)) = 2^(a+1)*11^e*(∏ q ∈ P,q))
    (forced : ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P)
    (sub : F ⊆ P) (avoid : Disjoint ({3,5,7,31,43,61,127,241} : Finset ℕ) F)
    (E : (2^(2*p)+1)*(∏ q ∈ F,(q+1)) = 5*(2^u*11^b)*(∏ q ∈ F,q))
    (large : 7 ≤ p) : 550 ≤ b := by
  let x := ∏ q ∈ F,(q+1)
  let y := ∏ q ∈ F,q
  let K := 2^(2*p)
  have yp : 0 < y := prod_pos fun q hq => (hp _ (sub hq)).pos
  have le : y ≤ x := prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  have eq : (K+1)*x = 5*(2^u*11^b)*y := E
  have t := subsetRatio hp bal (union_subset forced sub)
  rw [prod_union avoid,prod_union avoid] at t
  let C : Finset ℕ := {3,5,7,31,43,61,127,241}
  have c : (∏ q ∈ C, (q+1)) = 5582618624*93 := by decide
  have d : (∏ q ∈ C, q) = 2809875635*93 := by decide
  change (1+11^e)*((∏ q ∈ C, (q+1))*x) < 2*11^e*((∏ q ∈ C,q)*y) at t
  rw [c,d] at t
  have cap : 5582618624*x < 2*2809875635*y := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (93*11^e))
    linarith only [t,Nat.zero_le x]
  have hk : 16384 ≤ K := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 ≤ 2*p)
  have upper : 5000*11^b*2^u < 1007*K := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le y)
    have a₁ := Nat.mul_lt_mul_of_pos_left cap (Nat.succ_pos K)
    have a₂ := Nat.mul_le_mul_right y hk
    linarith only [a₁,a₂,eq,yp]
  have m : 2^u ≤ K := by
    have v := Nat.mul_le_mul_right (2^u) (show 1 ≤ 11^b from Nat.one_le_pow _ _ (by decide : 0 < 11))
    linarith only [v,upper]
  let k := 2*p-u
  have split : K = 2^k * 2^u := by
    unfold k K
    rw [← pow_add,Nat.sub_add_cancel ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp m)]
  apply dyadicGap (k := k)
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^u*y))
    have a₁ := Nat.mul_le_mul_left K le
    rw [split] at a₁ eq
    linarith only [a₁,eq,yp,le]
  · rw [split] at upper
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^u))
    linarith only [upper]

lemma size_sieve {a e : ℕ} {P : Finset ℕ} (hp : ∀ q ∈ P, Nat.Prime q)
    (bal : (2^a+1)*(1+11^e)*(∏ q ∈ P,(q+1)) = 2^(a+1)*11^e*(∏ q ∈ P,q))
    (forced : ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P)
    (r : ℕ) (hr : r ∈ P) (out : r ∉ ({3,5,7,31,43,61,127,241} : Finset ℕ)) :
    151 ≤ r := by
  let C : Finset ℕ := {3,5,7,31,43,61,127,241}
  have h := subsetRatio hp bal (insert_subset hr forced)
  rw [prod_insert out,prod_insert out] at h
  have c : (∏ q ∈ C, (q+1)) = 5582618624*93 := by decide
  have d : (∏ q ∈ C, q) = 2809875635*93 := by decide
  change (1+11^e)*((r+1)*(∏ q ∈ C, (q+1))) < 2*11^e*(r*(∏ q ∈ C,q)) at h
  rw [c,d] at h
  by_contra! low
  have h' := Nat.mul_le_mul_left (11^e) (show r ≤ 150 by omega)
  linarith only [h,h',Nat.zero_le r,Nat.zero_le (11^e)]

-- The layer divisibility argument is also in the merged parent by @e-zl.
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

lemma isolateIndex {P : Finset ℕ} {a e p : ℕ}
    (ha : 64 ≤ a) (ha4 : a%4 = 2) (hp : ∀ q ∈ P, Nat.Prime q)
    (forced : ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P)
    (bal : (2^a+1)*(1+11^e)*(∏ q ∈ P,(q+1)) = 2^(a+1)*11^e*(∏ q ∈ P,q))
    (dv : p ∣ a/2) (large : 7 ≤ p) (big : 11^e ≤ 2^(2*p)) :
    ∃ F ⊆ P, 3 ∉ F ∧ 5 ∉ F ∧ ∃ u : ℕ, ∃ b ≤ e, ∃ k, k + u = 2*p ∧
      4*11^b < 2^k ∧ 2^k < 5*11^b ∧
      (2^(2*p)+1)*(∏ q ∈ F,(q+1)) = 5*(2^u*11^b)*(∏ q ∈ F,q) ∧
      (7 ∈ F → 8*2^k < 35*11^b ∧ (b = 2 ∨ 13 ≤ b)) ∧
      (7 ∉ F → 32*11^b < 7*2^k ∧ (b = 6 ∨ 19 ≤ b)) ∧
      (Disjoint ({3,5,7,31,43,61,127,241} : Finset ℕ) F → 550 ≤ b) := by
  obtain ⟨hd,hbase⟩ := indexLayer ha4 dv
  have h3 : 3 ∈ P := forced (by decide)
  have h5 : 5 ∈ P := forced (by decide)
  have h7 : 7 ∈ P := forced (by decide)
  obtain ⟨F,hF,f3,f5,u,b,hb,E⟩ := normalizeCut hp h3 h5 bal (by omega) hd hbase
  obtain ⟨k,ku,lo,hi,w,z⟩ := windows hp h3 h5 h7 bal hF f3 f5 E big
  obtain ⟨v₁,v₂⟩ := exponentWindows lo hi
  exact ⟨F,hF,f3,f5,u,b,hb,k,ku,lo,hi,E,fun h => ⟨w h,v₁ (w h)⟩,
    fun h => ⟨z h,v₂ (z h)⟩,fun dis => tailCost hp bal forced hF dis E large⟩

/-- 7 is present. The local exponent is 2 or at least 13. -/
def H1 : Prop :=
  ∀ b : ℕ, (b = 2 ∨ 13 ≤ b) → ∃ D : ℕ, ∀ (p k u : ℕ) (F : Finset ℕ),
    p.Prime → 7 ≤ p → k + u = 2*p →
    (∀ q ∈ F, Nat.Prime q ∧ (q ∈ ({7,31,43,61,127,241} : Finset ℕ) ∨ 151 ≤ q)) →
    7 ∈ F → 4*11^b < 2^k → 8*2^k < 35*11^b →
    (2^(2*p)+1)*(∏ q ∈ F,(q+1)) = 5*(2^u*11^b)*(∏ q ∈ F,q) →
    p ≤ D

/-- 7 is absent but the set meets another forced prime. -/
def H2 : Prop :=
  ∀ b : ℕ, (b = 6 ∨ 19 ≤ b) → ∃ D : ℕ, ∀ (p k u : ℕ) (F : Finset ℕ),
    p.Prime → 7 ≤ p → k + u = 2*p →
    (∀ q ∈ F, Nat.Prime q ∧ (q ∈ ({7,31,43,61,127,241} : Finset ℕ) ∨ 151 ≤ q)) →
    7 ∉ F → ¬Disjoint ({3,5,7,31,43,61,127,241} : Finset ℕ) F →
    32*11^b < 7*2^k → 2^k < 5*11^b →
    (2^(2*p)+1)*(∏ q ∈ F,(q+1)) = 5*(2^u*11^b)*(∏ q ∈ F,q) →
    p ≤ D

/-- No forced prime occurs. This case requires at least 550 factors of 11. -/
def H3 : Prop :=
  ∀ b : ℕ, 550 ≤ b → ∃ D : ℕ, ∀ (p k u : ℕ) (F : Finset ℕ),
    p.Prime → 7 ≤ p → k + u = 2*p →
    (∀ q ∈ F, Nat.Prime q ∧ (q ∈ ({7,31,43,61,127,241} : Finset ℕ) ∨ 151 ≤ q)) →
    Disjoint ({3,5,7,31,43,61,127,241} : Finset ℕ) F →
    32*11^b < 7*2^k → 2^k < 5*11^b →
    (2^(2*p)+1)*(∏ q ∈ F,(q+1)) = 5*(2^u*11^b)*(∏ q ∈ F,q) →
    p ≤ D

lemma localBound (h₁ : H1) (h₂ : H2) (h₃ : H3) (b : ℕ) :
    ∃ D : ℕ, ∀ (p k u : ℕ) (F : Finset ℕ),
      p.Prime → 7 ≤ p → k + u = 2*p →
      (∀ q ∈ F, Nat.Prime q ∧ (q ∈ ({7,31,43,61,127,241} : Finset ℕ) ∨ 151 ≤ q)) →
      4*11^b < 2^k → 2^k < 5*11^b →
      (2^(2*p)+1)*(∏ q ∈ F,(q+1)) = 5*(2^u*11^b)*(∏ q ∈ F,q) →
      (7 ∈ F → 8*2^k < 35*11^b ∧ (b = 2 ∨ 13 ≤ b)) →
      (7 ∉ F → 32*11^b < 7*2^k ∧ (b = 6 ∨ 19 ≤ b)) →
      (Disjoint ({3,5,7,31,43,61,127,241} : Finset ℕ) F → 550 ≤ b) → p ≤ D := by
  classical
  have supply {W : Prop} {T : ℕ → Prop} (f : W → ∃ d, T d) : ∃ d, W → T d := by
    by_cases w : W
    · obtain ⟨d,hd⟩ := f w
      exact ⟨d,fun _ => hd⟩
    · exact ⟨0,fun h => (w h).elim⟩
  obtain ⟨d₁,r₁⟩ := supply (h₁ b)
  obtain ⟨d₂,r₂⟩ := supply (h₂ b)
  obtain ⟨d₃,r₃⟩ := supply (h₃ b)
  refine ⟨d₁+d₂+d₃,?_⟩
  intro p k u F prime large ku allowed lo hi eq one two three
  by_cases m : 7 ∈ F
  · have v := r₁ (one m).2 p k u F prime large ku allowed m lo (one m).1 eq
    omega
  by_cases z : Disjoint ({3,5,7,31,43,61,127,241} : Finset ℕ) F
  · have v := r₃ (three z) p k u F prime large ku allowed z (two m).1 hi eq
    omega
  · have v := r₂ (two m).2 p k u F prime large ku allowed m z (two m).1 hi eq
    omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R2.H1 := by
  classical
  intro h₁ h₂ h₃ e _ _
  choose D hD using localBound h₁ h₂ h₃
  let M := max (2*e+7) ((range (e+1)).sup D)
  refine ⟨2^(2*M)+2,?_⟩
  intro a P ha ha4 hP _ force _ bal p prime dv _
  have hp : ∀ q ∈ P, Nat.Prime q := fun q hq => (hP q hq).1
  have bound : p ≤ M := by
    by_cases small : p ≤ 2*e+7
    · exact small.trans (le_max_left _ _)
    have large : 7 ≤ p := by omega
    have big : 11^e ≤ 2^(2*p) := by
      calc
        _ ≤ (2^4)^e := Nat.pow_le_pow_left (by decide : 11 ≤ 2^4) e
        _ = 2^(4*e) := (pow_mul _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    obtain ⟨F,hF,f3,f5,u,b,hb,k,ku,lo,hi,eq,one,two,three⟩ :=
      isolateIndex ha ha4 hp force bal dv large big
    have allowed : ∀ q ∈ F, Nat.Prime q ∧ (q ∈ ({7,31,43,61,127,241} : Finset ℕ) ∨ 151 ≤ q) := by
      intro q hq
      refine ⟨hp _ (hF hq),?_⟩
      by_cases z : q ∈ ({3,5,7,31,43,61,127,241} : Finset ℕ)
      · simp only [mem_insert,mem_singleton] at z ⊢
        exact Or.inl ((z.resolve_left (fun t => f3 (t ▸ hq))).resolve_left (fun t => f5 (t ▸ hq)))
      exact Or.inr (size_sieve hp bal force q (hF hq) z)
    have v := hD b p k u F prime large ku allowed lo hi eq one two three
    exact v.trans ((le_sup (f := D) (mem_range.mpr (Nat.lt_succ_of_le hb))).trans
      (le_max_right _ _))
  obtain ⟨r,rp,rd,ro⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R2.primitive_seed
    (j := 0) ha4 hP bal prime (by simpa using dv)
  have rd' : r ∣ 2^(2*p)+1 := by
    change r ∣ 2^(2*p^(0+1))+1 at rd
    simpa using rd
  have rr := Nat.le_of_dvd (by positivity) rd'
  refine ⟨r,rp,by simpa using ro,?_⟩
  intro q _ hq
  have qle := Nat.le_of_dvd (Nat.succ_pos _) hq
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 2 bound)
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1
