import OMAStatements.S_oeis_a092605

/-!
# Recover the density of regular primes by binomial thinning

Source: https://oeis.org/A092605
Credit: @winsid96

The two arithmetic estimates are open. The transfer uses bounded weights
even for primes of very high index. It needs no moment bounds. The prime
2 contributes a spurious zero index, removed at the end.
-/

namespace OMA.R_oeis_a092605_R1

open Finset Filter Topology OMA.S_oeis_a092605

section

/-- Probability generating function for the number retained out of n hits. -/
lemma binomial (n : ℕ) (t : ℝ) :
    ∑ j ∈ range (n+1), t^j * ((2:ℝ)^j * (n.choose j : ℝ) / 3^n) =
      ((t*2+1)/3)^n := by
  simp only [div_pow, add_pow (t*2) 1 n, one_pow, mul_one, mul_pow,
    sum_div, mul_div_assoc, mul_assoc]

lemma truncate (n K : ℕ) (t : ℝ) (ht : |t| ≤ 1) :
    |((t*2+1)/3)^n - ∑ j ∈ range K, t^j * ((2:ℝ)^j * (n.choose j : ℝ) / 3^n)| ≤
      (if K ≤ n then (1:ℝ) else 0) := by
  rw [← binomial]
  by_cases hk : K ≤ n
  · rw [if_pos hk, ← sum_sdiff (range_mono (show K ≤ n+1 by omega)), add_sub_cancel_right]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ range (n+1) \ range K, (1:ℝ)^j * ((2:ℝ)^j * (n.choose j : ℝ) / 3^n) := by
        apply sum_le_sum
        intro j _
        rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^j * (n.choose j : ℝ) / 3^n))]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity)
      _ ≤ ∑ j ∈ range (n+1), (1:ℝ)^j * ((2:ℝ)^j * (n.choose j : ℝ) / 3^n) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun j _ _ => by positivity)
      _ = 1 := by rw [binomial]; norm_num
  · rw [if_neg hk, sum_subset (range_mono (show n+1 ≤ K by omega)) (by
      intro j _ hj
      rw [mem_range] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega : n < j)]
      simp), sub_self, abs_zero]

lemma average (S : Finset ℕ) (I : ℕ → ℕ) (K : ℕ) (t : ℝ) (ht : |t| ≤ 1) :
    let M := fun j : ℕ => (∑ p ∈ S, (2:ℝ)^j * ((I p).choose j : ℝ) / 3^(I p)) / S.card
    |(∑ p ∈ S, ((t*2+1)/3)^I p) / (S.card:ℝ) - ∑ j ∈ range K, t^j * M j| ≤
      ((S.filter fun p => K ≤ I p).card : ℝ) / S.card := by
  dsimp only
  simp_rw [← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm, ← sub_div, ← sum_sub_distrib,
    abs_div, abs_of_nonneg (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card), natCast_card_filter]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun p _ => truncate (I p) K t ht)) (by positivity)

/-- The local balance equations determine each level up to the same
unknown scalar. No convergence of level zero is assumed. -/
lemma levels (M : ℕ → ℕ → ℝ)
    (h : ∀ j : ℕ, Tendsto (fun x => M x (j+1) - M x j / (3*((j:ℝ)+1))) atTop (𝓝 0))
    (j : ℕ) :
    Tendsto (fun x => M x j - M x 0 * ((1/3:ℝ)^j / j.factorial)) atTop (𝓝 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hf : (0:ℝ) < j.factorial := by positivity
    have hf' : (1/3:ℝ)^(j+1) / (j+1).factorial =
        ((1/3:ℝ)^j / j.factorial) / (3*((j:ℝ)+1)) := by
      rw [Nat.factorial_succ,pow_succ]
      push_cast
      field_simp
    have H := (h j).add (ih.div_const (3*((j:ℝ)+1)))
    rw [zero_div,add_zero] at H
    refine H.congr' (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hf']
    ring

lemma polynomials (M : ℕ → ℕ → ℝ)
    (h : ∀ j : ℕ, Tendsto (fun x => M x (j+1) - M x j / (3*((j:ℝ)+1))) atTop (𝓝 0))
    (K : ℕ) (t : ℝ) :
    Tendsto (fun x => (∑ j ∈ range K, t^j * M x j) -
      M x 0 * ∑ j ∈ range K, (t/3)^j / j.factorial) atTop (𝓝 0) := by
  have H : Tendsto (fun x => ∑ j ∈ range K, t^j *
      (M x j - M x 0 * ((1/3:ℝ)^j / j.factorial))) atTop
      (𝓝 (∑ _j ∈ range K, (0:ℝ))) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    simpa only [mul_zero] using (levels M h j).const_mul (t^j)
  rw [sum_const_zero] at H
  refine H.congr' (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [show t/3 = t*(1/3) by ring, mul_pow]
  ring

end

section

/-- Approximate the generating function on the closed unit interval in
absolute value. Tightness allows truncation even at the boundary. -/
lemma pgf (P : ℕ → Finset ℕ) (I : ℕ → ℕ) (M : ℕ → ℕ → ℝ)
    (hM : ∀ x j, M x j = (∑ p ∈ P x, (2:ℝ)^j * ((I p).choose j : ℝ) / 3^(I p)) / (P x).card)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ x in atTop,
      (((P x).filter fun p => K ≤ I p).card : ℝ) / (P x).card ≤ ε)
    (hbal : ∀ j : ℕ, Tendsto (fun x => M x (j+1) - M x j / (3*((j:ℝ)+1))) atTop (𝓝 0))
    (t : ℝ) (ht : |t| ≤ 1) :
    Tendsto (fun x => (∑ p ∈ P x, ((t*2+1)/3)^I p) / ((P x).card:ℝ) -
      M x 0 * Real.exp (t/3)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp : 0 < ε/4 := by positivity
  obtain ⟨K₀,hK₀⟩ := htail _ hp
  have htend : Tendsto (fun K : ℕ => ∑ j ∈ range K, (t/3)^j / j.factorial) atTop
      (𝓝 (Real.exp (t/3))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (t/3)).tendsto_sum_nat
  obtain ⟨K,hk,hk'⟩ := ((eventually_ge_atTop K₀).and (Metric.tendsto_nhds.mp htend _ hp)).exists
  filter_upwards [hK₀, Metric.tendsto_nhds.mp (polynomials M hbal K t) _ hp] with x h0 hpoly
  have hav : |(∑ p ∈ P x, ((t*2+1)/3)^I p) / ((P x).card:ℝ) -
      ∑ j ∈ range K, t^j * M x j| ≤ ε/4 := by
    simp_rw [hM]
    refine (average (P x) I K t ht).trans (le_trans ?_ h0)
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
    intro p h
    rw [mem_filter] at h ⊢
    exact ⟨h.1, le_trans hk h.2⟩
  have hm : |M x 0| ≤ 1 := by
    have hn : 0 ≤ M x 0 := by rw [hM]; positivity
    rw [abs_of_nonneg hn, hM]
    by_cases hx : (P x).card = 0
    · simp [hx]
    rw [div_le_iff₀ (by positivity), one_mul]
    calc
      _ ≤ ∑ _p ∈ P x, (1:ℝ) := by
        refine sum_le_sum fun p _ => ?_
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
        exact div_le_self zero_le_one (one_le_pow₀ (by norm_num))
      _ = _ := by simp
  rw [Real.dist_eq] at hk'
  rw [Real.dist_eq, sub_zero] at hpoly ⊢
  have hs : |M x 0 * ((∑ j ∈ range K, (t/3)^j / j.factorial) - Real.exp (t/3))| ≤ ε/4 := by
    rw [abs_mul]
    exact (mul_le_mul hm hk'.le (abs_nonneg _) zero_le_one).trans (by simp)
  rw [abs_le] at hav hs
  rw [abs_lt] at hpoly ⊢
  constructor <;> linarith only [hav.1,hav.2,hs.1,hs.2,hpoly.1,hpoly.2,he]

/-- At t = 1 the generating function is normalized. At t = -1/2
it detects exactly the original zero counts, before thinning. -/
lemma zero_limit (P : ℕ → Finset ℕ) (I : ℕ → ℕ) (M : ℕ → ℕ → ℝ)
    (hM : ∀ x j, M x j = (∑ p ∈ P x, (2:ℝ)^j * ((I p).choose j : ℝ) / 3^(I p)) / (P x).card)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ x in atTop,
      (((P x).filter fun p => K ≤ I p).card : ℝ) / (P x).card ≤ ε)
    (hbal : ∀ j : ℕ, Tendsto (fun x => M x (j+1) - M x j / (3*((j:ℝ)+1))) atTop (𝓝 0))
    (hP : ∀ᶠ x in atTop, (P x).Nonempty) :
    Tendsto (fun x => (((P x).filter fun p => I p = 0).card : ℝ) / (P x).card)
      atTop (𝓝 (Real.exp (-1/2))) := by
  have h1 := pgf P I M hM htail hbal 1 (by norm_num)
  have h2 := pgf P I M hM htail hbal (-1/2) (by norm_num)
  have h := h2.sub (h1.mul_const (Real.exp (-1/2)))
  rw [zero_mul, sub_zero] at h
  have h' := h.add_const (Real.exp (-1/2))
  rw [zero_add] at h'
  refine h'.congr' ?_
  filter_upwards [hP] with x hx
  have hc : ((P x).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx.card_pos.ne'
  have hz (n : ℕ) : (0:ℝ)^n = if n = 0 then 1 else 0 := by cases n <;> simp
  have hexp : Real.exp (-1/2/3) = Real.exp (1/3) * Real.exp (-1/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [show ((1:ℝ)*2+1)/3=1 by norm_num, one_pow, sum_const, nsmul_eq_mul,
    mul_one, div_self hc, show ((-1/2:ℝ)*2+1)/3=0 by norm_num, hz, hexp, natCast_card_filter]
  ring

end

/-- The empirical distributions of indices of irregularity are tight. -/
def H1 : Prop :=
  let I := fun p : ℕ =>
    ((Icc 1 ((p-3)/2)).filter fun k => (p:ℤ) ∣ (bernoulli (2*k)).num).card
  let P := fun x : ℕ => (range (x+1)).filter Nat.Prime
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ x in atTop,
    (((P x).filter fun p => K ≤ I p).card : ℝ) / (P x).card ≤ ε

/-- Retain each divisibility hit independently with probability 2/3.
For each fixed j the frequencies of retaining j and j+1 hits obey
asymptotic Poisson balance with mean 1/3. -/
def H2 : Prop :=
  let I := fun p : ℕ =>
    ((Icc 1 ((p-3)/2)).filter fun k => (p:ℤ) ∣ (bernoulli (2*k)).num).card
  let P := fun x : ℕ => (range (x+1)).filter Nat.Prime
  let M := fun x j : ℕ =>
    (∑ p ∈ P x, (2:ℝ)^j * ((I p).choose j : ℝ) / 3^(I p)) / (P x).card
  ∀ j : ℕ, Tendsto (fun x => M x (j+1) - M x j / (3*((j:ℝ)+1))) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a092605.main := by
  intro ht hb
  let I := fun p : ℕ =>
    ((Icc 1 ((p-3)/2)).filter fun k => (p:ℤ) ∣ (bernoulli (2*k)).num).card
  let P := fun x : ℕ => (range (x+1)).filter Nat.Prime
  let M := fun x j : ℕ =>
    (∑ p ∈ P x, (2:ℝ)^j * ((I p).choose j : ℝ) / 3^(I p)) / (P x).card
  have hp (x : ℕ) (hx : 2 ≤ x) : 2 ∈ P x := by
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two⟩
  have hz := zero_limit P I M (fun _ _ => rfl) ht hb
    ((eventually_ge_atTop 2).mono fun x hx => ⟨2, hp x hx⟩)
  have hπ : Tendsto (fun x => ((P x).card : ℝ)) atTop atTop := by
    have hP : Tendsto (fun x => (P x).card) atTop atTop := by
      simpa only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
      P, Function.comp_def] using (show Tendsto (fun x => Nat.primeCounting x) atTop atTop
          from Nat.tendsto_primeCounting)
    exact tendsto_natCast_atTop_atTop.comp hP
  have h := hz.sub hπ.inv_tendsto_atTop
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hset : (↑(((P x).filter fun p => I p = 0).erase 2) : Set ℕ) =
      {p : ℕ | p ≤ x ∧ IsRegularPrime p} := by
    ext p
    simp only [mem_coe, mem_erase, mem_filter, P, mem_range, Nat.lt_succ_iff,
      I, card_eq_zero, filter_eq_empty_iff, Set.mem_ofPred_eq, IsRegularPrime]
    tauto
  have hm : 2 ∈ (P x).filter fun p => I p = 0 :=
    mem_filter.mpr ⟨hp x hx, by simp [I]⟩
  have he := card_erase_add_one hm
  dsimp only [Pi.inv_apply]
  rw [← hset, Set.ncard_coe_finset, ← he, Nat.cast_add, Nat.cast_one, add_div, one_div,
    add_sub_cancel_right]

end OMA.R_oeis_a092605_R1
