import OMAReductions.R_Erdos699_erdos_699_R1_H2_R2_H1_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic

/-!
CRT sieve for the finite cubic endpoint problem of Erdős 699.
The endpoint conditions are those in Plasma AI's cubic follow-up note.
We incorporate the odd row part u into a bound on both whole CRT blocks
and into a linear filter on the column. Only n−1 needs factoring.

Independent numerical check of the remaining two hypotheses, without
using the block bounds. For each allowed h and odd u with n ≥ 8, split
m = (n−1)/gcd(3,n−1) in every way by assigning each full prime power
to a or b. For b > 1 take r = a * (inverse of a modulo b), else r = 0.
Test r and, for H2, r+m. After the range and u ∣ 3*j filters there
were 1556 columns in 855683 rows for H1 and 13668 in 427841 rows for
H2. None passed the n−2 test. These counts are evidence only.
-/

-- Reduction Erdos699.erdos_699.R1.H2.R2.H1.R1.H1.R1 of step Erdos699.erdos_699.R1.H2.R2.H1.R1.H1
-- Credit: @winsid96

namespace OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H1_R1

/-- The quadratic and cubic tests together force a linear congruence. -/
theorem linear_filter {n u j : ℕ} (hu : Odd u) (hun : u ∣ n)
    (hj : 3 < j) (hjn : j ≤ n)
    (h₂ : u ∣ 3*j*(n-j)) (h₃ : u ∣ j*(j-1)*(j-2)) : u ∣ 3*j := by
  have hs : u ∣ 3*j*j := by
    apply (Nat.dvd_add_right h₂).mp
    rw [← Nat.mul_add, Nat.sub_add_cancel hjn]
    exact dvd_mul_of_dvd_right hun _
  apply (Nat.coprime_two_left.mpr hu).symm.dvd_of_dvd_mul_left
  apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hs (j-3))).mp
  have eq : 3*j*j*(j-3) + 2*(3*j) = 3*(j*(j-1)*(j-2)) := by
    obtain ⟨r, hr⟩ : ∃ r, j = r+3 := ⟨j-3, by omega⟩
    rw [hr, show r+3-1=r+2 by omega, show r+3-2=r+1 by omega, Nat.add_sub_cancel]
    ring
  rw [eq]
  exact dvd_mul_of_dvd_right h₃ _

private theorem reflected {n j : ℕ} (hj : 3 < j) (hjn : 2*j ≤ n)
    (hd : n-2 ∣ j*(j-1)*(j-2)) : n-2 ∣ (n-j)*(n-j-1)*(n-j-2) := by
  have ha : n-2 ∣ (n-2) * ((j-1)*(j-2) + (n-j-1)*(n-j-2)) := dvd_mul_right _ _
  have eq : (n-2) * ((j-1)*(j-2) + (n-j-1)*(n-j-2)) =
      (n-2)*((j-2)*(n-j-2)) + (j*(j-1)*(j-2) + (n-j)*(n-j-1)*(n-j-2)) := by
    obtain ⟨r, hr⟩ : ∃ r, j = r+2 := ⟨j-2, by omega⟩
    obtain ⟨s, hs⟩ : ∃ s, n = j+(s+2) := ⟨n-j-2, by omega⟩
    rw [hs, Nat.add_sub_cancel_left, hr]
    simp only [show r+2-1 = r+1 by omega, show s+2-1 = s+1 by omega, Nat.add_sub_cancel,
      show r+2+(s+2)-2 = r+2+s by omega]
    ring
  rw [eq] at ha
  exact (Nat.dvd_add_right hd).mp ((Nat.dvd_add_right (dvd_mul_right _ _)).mp ha)

private theorem shrink_cubic {n x k d : ℕ}
    (hn : 2 ≤ n) (hx : 2 ≤ x) (hk : k < d) (he : d*x = (n-1)*k)
    (hc : n-2 ∣ x*(x-1)*(x-2)) : n-2 ∣ k*(d-k)*(2*d-k) := by
  have eq : (d:ℤ)*x = (n-1 : ℤ)*k := by
    have h := congrArg (fun t : ℕ => (t:ℤ)) he
    simpa [Nat.cast_sub (by omega : 1 ≤ n)] using h
  have hh : (k:ℤ) ≡ (d:ℤ)*x [ZMOD (n:ℤ)-2] := by
    rw [Int.modEq_iff_dvd, eq]
    exact ⟨k, by ring⟩
  have hprod := (hh.mul (hh.sub_left (d:ℤ))).mul (hh.sub_left (2*d:ℤ))
  apply Int.natCast_dvd_natCast.mp
  push_cast [Nat.cast_sub hn, Nat.cast_sub hk.le, Nat.cast_sub (show k ≤ 2*d by omega)]
  apply Int.modEq_zero_iff_dvd.mp
  apply hprod.trans
  apply Int.modEq_zero_iff_dvd.mpr
  have cast := Int.natCast_dvd_natCast.mpr hc
  push_cast [Nat.cast_sub hn, Nat.cast_sub hx, Nat.cast_sub (show 1 ≤ x by omega)] at cast
  rw [show (d:ℤ)*x*(d-d*x)*(2*d-d*x) =
      (d:ℤ)^3*(x*(x-1)*(x-2)) by ring]
  exact dvd_mul_of_dvd_right cast _

/-- A whole divisor block a of n−1 assigned to either endpoint forces
its complementary block d to be large, even if a is not a prime power. -/
theorem block_bound {n u x a d : ℕ} (hu : Odd u) (hun : u ∣ n)
    (hx : 3 < x) (hl : x < n-1) (ha : a ∣ x) (had : n-1 = a*d)
    (hf : u ∣ 3*x) (hc : n-2 ∣ x*(x-1)*(x-2)) :
    2*u*(n-2) < 3*d^3 := by
  obtain ⟨k, he⟩ := ha
  have hkp : 0 < k := by
    by_contra! hz
    rw [show k=0 by omega, Nat.mul_zero] at he
    omega
  have hk : k < d := Nat.lt_of_mul_lt_mul_left (by rwa [he, had] at hl)
  have eq : d*x = (n-1)*k := by rw [he, had]; ring
  have hn : 2 ≤ n := by omega
  have hv := shrink_cubic hn (by omega : 2 ≤ x) hk eq hc
  have hu2 : u.Coprime (n-2) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have gd : u.gcd (n-2) ∣ n := (Nat.gcd_dvd_left _ _).trans hun
    have gd2 : u.gcd (n-2) ∣ 2 := by
      have ht := Nat.dvd_sub gd (Nat.gcd_dvd_right u (n-2))
      rwa [Nat.sub_sub_self hn] at ht
    exact Nat.eq_one_of_dvd_one (by
      have e := Nat.dvd_gcd (Nat.gcd_dvd_left u (n-2)) gd2
      rwa [(Nat.coprime_two_left.mpr hu).symm.gcd_eq_one] at e)
  have huk : u ∣ 3*k := by
    have cop : u.Coprime a := Nat.Coprime.of_dvd hun
      (show a ∣ n-1 from ⟨d, had⟩) ((Nat.coprime_self_sub_right (by omega)).mpr
        (Nat.coprime_one_right _))
    apply cop.dvd_of_dvd_mul_left
    rw [he] at hf
    convert hf using 1
    ring
  have key : u*(n-2) ∣ 3*(k*(d-k)*(2*d-k)) := by
    apply hu2.mul_dvd_of_dvd_of_dvd
    · rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left huk _) _
    · exact dvd_mul_of_dvd_right hv _
  have h1 : 0 < d-k := by omega
  have h2 : 0 < 2*d-k := by omega
  have sm := Nat.le_of_dvd (by positivity) key
  have hq : 4*(k*(d-k)) ≤ d^2 := by
    have hd : (d-k+k)^2 = d^2 := by rw [Nat.sub_add_cancel hk.le]
    rcases le_total k (d-k) with h | h
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
      rw [← hd, ht]
      nlinarith
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
      generalize d-k = w at ht hd ⊢
      rw [← hd, ht]
      nlinarith
  calc
    2*u*(n-2) = 2*(u*(n-2)) := by ring
    _ ≤ 2*(3*(k*(d-k)*(2*d-k))) := Nat.mul_le_mul_left _ sm
    _ < 2*(3*(k*(d-k)*(2*d))) := by gcongr; omega
    _ = 3*(4*(k*(d-k)))*d := by ring
    _ ≤ 3*d^2*d := by gcongr
    _ = 3*d^3 := by ring

/-- The two endpoints are both divisible by their assigned factors
of m, so the residue for the column is unique modulo m. -/
private theorem column {n u j m g : ℕ} (hu : Odd u) (hun : u ∣ n)
    (hj : 3 < j) (hjn : 2*j ≤ n) (hm : n-1 = g*m)
    (hd : m ∣ j*(n-j)) (hf : u ∣ 3*j) (hc : n-2 ∣ j*(j-1)*(j-2)) :
    ∃ (a b : ℕ) (co : a.Coprime b), a*b = m ∧
      2*u*(n-2) < 3*(g*a)^3 ∧ 2*u*(n-2) < 3*(g*b)^3 ∧
      j % m = (Nat.chineseRemainder co 0 1).val := by
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hd
  have hb' : b ∣ j-1 := by
    have hbn : b ∣ n-1 := by
      rw [hm, ← hab]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    rw [show j-1 = n-1-(n-j) by omega]
    exact Nat.dvd_sub hbn hb
  have co : a.Coprime b := Nat.Coprime.of_dvd ha hb'
    ((Nat.coprime_self_sub_right (by omega)).mpr (Nat.coprime_one_right _))
  refine ⟨a, b, co, hab, ?_, ?_, ?_⟩
  · have hf' : u ∣ 3*(n-j) := by
      rw [Nat.mul_sub]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right hun 3) hf
    exact block_bound hu hun (by omega : 3 < n-j) (by omega) hb
      (by rw [hm, ← hab]; ring) hf' (reflected hj hjn hc)
  · exact block_bound hu hun hj (by omega) ha (by rw [hm, ← hab]; ring) hf hc
  · have ha' := Nat.modEq_zero_iff_dvd.mpr ha
    have ht := Nat.chineseRemainder_modEq_unique co ha'
      ((Nat.modEq_iff_dvd' (by omega : 1 ≤ j)).mpr hb').symm
    have hp : 0 < a*b := by
      by_contra! h
      rw [← hab, show a*b=0 by omega, Nat.mul_zero] at hm
      omega
    have hr := Nat.chineseRemainder_lt_mul co 0 1
      (Nat.ne_zero_of_mul_ne_zero_left hp.ne') (Nat.ne_zero_of_mul_ne_zero_right hp.ne')
    rw [← hab]
    exact Eq.trans ht (Nat.mod_eq_of_lt hr)

/-- If 3 does not divide n−1, each coprime split gives just one
candidate, the canonical CRT representative. -/
def H1 : Prop :=
  ∀ h u a b : ℕ, 2 ≤ h → h ≤ 76 → Odd u → 3*u^3 < 2^h →
    let n := 2^h*u
    (h ≤ 58 ∨ n ≤ 10^23) → ¬ 3 ∣ n-1 → a*b = n-1 →
    2*u*(n-2) < 3*a^3 → 2*u*(n-2) < 3*b^3 →
    ∀ co : a.Coprime b,
      let r := (Nat.chineseRemainder co 0 1).val
      3 < r → 2*r ≤ n → u ∣ 3*r → ¬ n-2 ∣ r*(r-1)*(r-2)

/-- Otherwise split one third of n−1 and test at most two lifts.
Here 3 is coprime to u, so the linear filter is u ∣ j. -/
def H2 : Prop :=
  ∀ h u a b : ℕ, 2 ≤ h → h ≤ 76 → Odd u → 3*u^3 < 2^h →
    let n := 2^h*u
    (h ≤ 58 ∨ n ≤ 10^23) → 3*(a*b) = n-1 →
    2*u*(n-2) < 3*(3*a)^3 → 2*u*(n-2) < 3*(3*b)^3 →
    ∀ co : a.Coprime b,
      let r := (Nat.chineseRemainder co 0 1).val
      ∀ j, (j = r ∨ j = r+a*b) → 3 < j → 2*j ≤ n → u ∣ j →
        ¬ n-2 ∣ j*(j-1)*(j-2)

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1.H1 := by
  intro one two h u j hh hu hb n lim hj hjn bad
  have hun : u ∣ n := dvd_mul_left _ _
  have h76 : h ≤ 76 := by
    by_contra! hv
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show 77 ≤ h by omega)
    have hpos : 0 < u := Nat.pos_of_dvd_of_pos hun (by omega)
    have hl : 2^h ≤ n := Nat.le_mul_of_pos_right _ hpos
    norm_num at hp lim
    omega
  have hf := linear_filter hu hun hj (by omega : j ≤ n)
    ((dvd_mul_right _ _).trans bad.1)
    (((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans bad.2)
  have hc : n-2 ∣ j*(j-1)*(j-2) := (dvd_mul_left _ _).trans bad.2
  have hd : n-1 ∣ 3*(j*(n-j)) := by
    rw [← Nat.mul_assoc]
    exact (dvd_mul_left _ _).trans bad.1
  by_cases h3 : 3 ∣ n-1
  · obtain ⟨m, hm⟩ := h3
    have hdiv : m ∣ j*(n-j) := by
      rw [hm] at hd
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd
    obtain ⟨a,b,co,hab,ha,hb',hr⟩ := column hu hun hj hjn hm hdiv hf hc
    have hju : u ∣ j := by
      have co3 : u.Coprime 3 := Nat.Coprime.of_dvd hun (show 3 ∣ n-1 from ⟨m,hm⟩)
        ((Nat.coprime_self_sub_right (by omega)).mpr (Nat.coprime_one_right _))
      exact co3.dvd_of_dvd_mul_left hf
    refine two h u a b hh h76 hu hb lim (by rw [hab, hm]) ha hb' co j ?_ hj hjn hju hc
    rw [hab, ← hr]
    by_cases hjm : j < m
    · exact Or.inl (Nat.mod_eq_of_lt hjm).symm
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : j-m < m)]
      omega
  · have co3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    obtain ⟨a,b,co,hab,ha,hb',hr⟩ := column hu hun hj hjn
      (show n-1 = 1*(n-1) by simp) (co3.dvd_of_dvd_mul_left hd) hf hc
    simp only [one_mul] at ha hb'
    rw [Nat.mod_eq_of_lt (by omega : j < n-1)] at hr
    have ht := one h u a b hh h76 hu hb lim h3 hab ha hb' co
    dsimp only at ht
    rw [← hr] at ht
    exact ht hj hjn hf hc

end OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H1_R1
