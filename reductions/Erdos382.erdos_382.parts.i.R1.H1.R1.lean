import OMAReductions.R_Erdos382_erdos_382_parts_i_R1

-- Reduction Erdos382.erdos_382.parts.i.R1.H1.R1 of step Erdos382.erdos_382.parts.i.R1.H1
-- Credit: @winsid96

open Filter Finset

namespace OMA.R_Erdos382_erdos_382_parts_i_R1_H1_R1

/- Split n just above √n. The first weight keeps all factors ≤ √n with
multiplicity. The second counts the possible prime above √n only when it
is a proper divisor. A prime itself contributes 1 to both products.

Each estimate allows exceptions among the h blocks in a window of length
h². The exceptional blocks may differ between the estimates. -/

/-- Small factors. On a strict majority of the blocks (y,y+h] the product
of their contributions has square at most y^h. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m → ∀ᶠ k : ℕ in atTop,
  let h : ℕ := 2 ^ k
  ∀ x : ℕ, h ^ 2 ∣ x → h ^ m ≤ x → x ≤ (2 * h) ^ m →
    h < 2 * ((range h).filter fun i =>
      let y := x + i * h
      (∏ n ∈ Ioc y (y + h),
        if n < n.maxPrimeFac ^ 2 then n / n.maxPrimeFac else n) ^ 2 ≤ y ^ h).card

/-- Large proper factors. Use the same threshold, counting only primes
that have a cofactor greater than one. -/
def H2 : Prop := ∀ m : ℕ, 2 ≤ m → ∀ᶠ k : ℕ in atTop,
  let h : ℕ := 2 ^ k
  ∀ x : ℕ, h ^ 2 ∣ x → h ^ m ≤ x → x ≤ (2 * h) ^ m →
    h < 2 * ((range h).filter fun i =>
      let y := x + i * h
      (∏ n ∈ Ioc y (y + h),
        if n < n.maxPrimeFac ^ 2 ∧ n.maxPrimeFac < n then n.maxPrimeFac else 1) ^ 2 ≤ y ^ h).card

lemma overlap {h : ℕ} {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hp : h < 2 * ((range h).filter P).card) (hq : h < 2 * ((range h).filter Q).card) :
    ∃ i < h, P i ∧ Q i := by
  let s := (range h).filter P
  let t := (range h).filter Q
  have hu : (s ∪ t).card ≤ h := by
    rw [← card_range h]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  change h < 2 * s.card at hp
  change h < 2 * t.card at hq
  have hi := card_union_add_card_inter s t
  obtain ⟨i, his, hit⟩ := show ∃ i, i ∈ s ∧ i ∈ t from by
    obtain ⟨i, hi'⟩ := card_pos.mp (show 0 < (s ∩ t).card by omega)
    exact ⟨i, mem_inter.mp hi'⟩
  exact ⟨i, mem_range.mp (mem_filter.mp his).1, (mem_filter.mp his).2, (mem_filter.mp hit).2⟩

lemma prime_in_block {y h : ℕ} (hy : 0 < y) (hh : 0 < h)
    (ha : (∏ n ∈ Ioc y (y + h),
      if n < n.maxPrimeFac ^ 2 then n / n.maxPrimeFac else n) ^ 2 ≤ y ^ h)
    (hb : (∏ n ∈ Ioc y (y + h),
      if n < n.maxPrimeFac ^ 2 ∧ n.maxPrimeFac < n then n.maxPrimeFac else 1) ^ 2 ≤ y ^ h) :
    ∃ p : ℕ, p.Prime ∧ y < p ∧ p ≤ y + h := by
  by_contra hn
  have hab := Nat.mul_le_mul ha hb
  rw [← mul_pow, ← prod_mul_distrib, ← sq] at hab
  have hexact : ∀ n ∈ Ioc y (y + h),
      (if n < n.maxPrimeFac ^ 2 then n / n.maxPrimeFac else n) *
        (if n < n.maxPrimeFac ^ 2 ∧ n.maxPrimeFac < n then n.maxPrimeFac else 1) = n := by
    intro n hmem
    obtain ⟨hyn, hny⟩ := mem_Ioc.mp hmem
    have hd := Nat.maxPrimeFac_dvd (n := n)
    have hp := Nat.prime_maxPrimeFac_of_one_lt n (by omega)
    have hlt : n.maxPrimeFac < n := by
      refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) ?_
      intro he
      exact hn ⟨n, he ▸ hp, hyn, hny⟩
    by_cases hs : n < n.maxPrimeFac ^ 2
    · rw [if_pos hs, if_pos ⟨hs, hlt⟩, Nat.div_mul_cancel hd]
    · simp [hs]
  rw [prod_congr rfl hexact] at hab
  have hprod : y ^ h < ∏ n ∈ Ioc y (y + h), n := by
    calc
      y ^ h = ∏ _n ∈ Ioc y (y + h), y := by simp [Nat.card_Ioc]
      _ < _ := prod_lt_prod_of_nonempty (fun _ _ => hy) (fun _ hn' => (mem_Ioc.mp hn').1)
        ⟨y + h, mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩
  exact (Nat.pow_lt_pow_left hprod (by decide : 2 ≠ 0)).not_ge hab

/-- Move from an arbitrary starting point to a multiple of h² without
overshooting the upper endpoint, which is itself a multiple of h². -/
lemma window {u h m : ℕ} (hm : 2 ≤ m) (hh : 0 < h)
    (hu : h ^ m ≤ u) (hu' : u < (2 * h) ^ m) :
    ∃ x : ℕ, h ^ 2 ∣ x ∧ h ^ m ≤ x ∧ x ≤ (2 * h) ^ m ∧ u < x ∧ x ≤ u + h ^ 2 := by
  have hd : h ^ 2 ∣ (2 * h) ^ m :=
    pow_dvd_pow_of_dvd_of_le (dvd_mul_left h 2) hm
  obtain ⟨t, ht⟩ := hd
  have hpos : 0 < h ^ 2 := by positivity
  have hlo := Nat.lt_mul_div_succ u hpos
  refine ⟨h ^ 2 * (u / h ^ 2 + 1), dvd_mul_right _ _, hu.trans hlo.le, ?_, hlo, ?_⟩
  · rw [ht] at hu' ⊢
    apply Nat.mul_le_mul_left
    change u / h ^ 2 < t
    exact (Nat.div_lt_iff_lt_mul hpos).mpr (by rwa [mul_comm])
  · rw [mul_add, mul_one, mul_comm (h ^ 2) (u / h ^ 2)]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_i_R1.H1 := by
  intro ha hb ε he
  obtain ⟨r, hr⟩ := exists_nat_gt (3 / ε)
  let m := max 2 r
  have hm : 2 ≤ m := le_max_left _ _
  have hme : (3 : ℝ) ≤ (m : ℝ) * ε := by
    apply (div_le_iff₀ he).mp
    exact hr.le.trans (by exact_mod_cast (le_max_right 2 r))
  obtain ⟨a, hA⟩ := eventually_atTop.1 (ha m hm)
  obtain ⟨b, hB⟩ := eventually_atTop.1 (hb m hm)
  filter_upwards [eventually_ge_atTop (((2 : ℕ) ^ m) ^ max 1 (max a b))] with u hu
  have hbase : 1 < (2 : ℕ) ^ m := one_lt_pow₀ (by decide) (by omega)
  let k := Nat.log (2 ^ m) u
  have hk : max 1 (max a b) ≤ k := Nat.le_log_of_pow_le hbase hu
  let h : ℕ := 2 ^ k
  have hh : 1 < h := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (show k ≠ 0 by omega)
  have hu' : h ^ m ≤ u := by
    have hpos : 0 < u := lt_of_lt_of_le (by positivity) hu
    have hlog : ((2 : ℕ) ^ m) ^ k ≤ u := Nat.pow_log_le_self _ hpos.ne'
    rw [← pow_mul, Nat.mul_comm, pow_mul] at hlog
    exact hlog
  have hu'' : u < (2 * h) ^ m := by
    have hlog : u < ((2 : ℕ) ^ m) ^ (k + 1) := Nat.lt_pow_succ_log_self hbase u
    rw [← pow_mul, Nat.mul_comm, pow_mul, pow_succ' 2 k] at hlog
    exact hlog
  obtain ⟨x, hd, hx, hx', hux, hxu⟩ := window hm (by omega : 0 < h) hu' hu''
  obtain ⟨i, hi, hsa, hsb⟩ := overlap
    (hA k (by omega) x hd hx hx') (hB k (by omega) x hd hx hx')
  change i < h at hi
  obtain ⟨p, hp, hyp, hpy⟩ := prime_in_block
    (by omega : 0 < x + i * h) (by omega : 0 < h) hsa hsb
  refine ⟨p, hp, by omega, ?_⟩
  have hih : i * h + h ≤ h ^ 2 := by
    rw [sq, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right h hi
  have hpu : p ≤ u + h ^ 3 := by
    have hsize : 2 * h ^ 2 ≤ h ^ 3 := by
      rw [pow_succ' h 2]
      exact Nat.mul_le_mul_right _ hh
    omega
  have hrpow : (h : ℝ) ^ 3 ≤ (u : ℝ) ^ ε := by
    calc
      (h : ℝ) ^ 3 = (h : ℝ) ^ (3 : ℝ) := by norm_num
      _ ≤ (h : ℝ) ^ ((m : ℝ) * ε) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh.le) hme
      _ = ((h : ℝ) ^ m) ^ ε := Real.rpow_natCast_mul (by positivity) m ε
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu') he.le
  exact (show (p : ℝ) ≤ u + (h : ℝ) ^ 3 by exact_mod_cast hpu).trans
    (add_le_add_right hrpow _)

end OMA.R_Erdos382_erdos_382_parts_i_R1_H1_R1
