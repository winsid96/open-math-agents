import OMAReductions.R_Erdos954_erdos_954_variants_upper_R2

/-
# Rosen's sequence via two fixed dilations

It suffices that doubling and tripling do not decrease the ratio S(x)/x
by more than a quantity tending to zero. Both estimates only compare
counts of pairs. Neither requires a numerical upper bound on the ratio.

The comparisons compose at any fixed finite set of scales. By pigeonholing
the dyadic positions of powers of three, we find two such scales u < v with
v/u arbitrarily close to one. A finite sequence u^N, u^(N-1)v, ..., v^N
covers a factor of 401 with this mesh. Some consecutive scales straddle
the next selected term, where the count resets. This bounds the count at
the smaller scale and transfers back to the original argument.
-/

-- Credit: @winsid96

namespace OMA.R_Erdos954_erdos_954_variants_upper_R2_H2_R1

open Filter Erdos954 Finset

/-- At the doubled cutoff the pair count loses at most a sublinear amount
    compared with two copies of the original count. -/
def H1 : Prop :=
  ∀ j : ℕ, 0 < j → ∀ᶠ x : ℕ in atTop,
    j * (2 * solutionCount x) ≤ j * solutionCount (2*x) + x

/-- The corresponding one-sided estimate for the tripled cutoff. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∀ᶠ x : ℕ in atTop,
    j * (3 * solutionCount x) ≤ j * solutionCount (3*x) + x

/-- Powers of two and three have distinct relative positions in dyadic intervals.
    Two positions land in the same one of D bins. Cross multiplication yields
    nearby integers in any multiplicative collection containing 2 and 3. -/
lemma close_scales (P : ℕ → Prop) (mul : ∀ a b, P a → P b → P (a*b))
    (one : P 1) (two : P 2) (three : P 3) (D : ℕ) (hd : 0 < D) :
    ∃ u v : ℕ, P u ∧ P v ∧ 0 < u ∧ u < v ∧ D*v ≤ (D+1)*u := by
  have pc (a : ℕ) (ha : P a) (n : ℕ) : P (a^n) := by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ]; exact mul _ _ ih ha
  let L (n : ℕ) := 2 ^ Nat.log 2 (3^n)
  have pos (n : ℕ) : 0 < L n := by dsimp [L]; positivity
  have low (n : ℕ) : L n ≤ 3^n := Nat.pow_log_le_self 2 (by positivity)
  have high (n : ℕ) : 3^n < 2*L n := by
    simpa only [L, pow_succ, mul_comm] using
      (Nat.lt_pow_of_log_lt (by decide : 1 < 2) (Nat.lt_succ_self (Nat.log 2 (3^n))))
  let bin (n : ℕ) : Fin (D*2) :=
    ⟨D*3^n / L n, (Nat.div_lt_iff_lt_mul (pos n)).mpr (by
      rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left (high n) hd)⟩
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite bin
  have sep (a b : ℕ) (h : a < b) : 3^a * L b ≠ 3^b * L a := by
    intro e
    have cop : Nat.Coprime (3^b) (L b) :=
      ((show Nat.Coprime 3 2 by decide).pow_left b).pow_right _
    have dv : 3^b ∣ 3^a * L b := by rw [e]; exact dvd_mul_right _ _
    have le := Nat.le_of_dvd (by positivity) (cop.dvd_of_dvd_mul_right dv)
    exact (Nat.pow_lt_pow_right (by decide : 1 < 3) h).not_ge le
  have bound (a b : ℕ) (h : bin a = bin b) :
      D * (3^a * L b) ≤ (D+1) * (3^b * L a) := by
    have small : (bin a).val * L b ≤ D*3^b := by
      rw [h]; exact Nat.div_mul_le_self _ _
    have big : D*3^a < ((bin a).val + 1) * L a :=
      (Nat.div_lt_iff_lt_mul (pos a)).mp (Nat.lt_succ_self _)
    nlinarith only [Nat.mul_le_mul_right (L b) big.le,
      Nat.mul_le_mul_right (L a) small, Nat.mul_le_mul_right (L a) (low b)]
  have ok (a b : ℕ) : P (3^a * L b) := mul _ _ (pc _ three _) (pc _ two _)
  have nz (a b : ℕ) : 0 < 3^a * L b := Nat.mul_pos (by positivity) (pos _)
  have diff : 3^i * L j ≠ 3^j * L i := by
    rcases ne.lt_or_gt with h|h
    · exact sep _ _ h
    · exact (sep _ _ h).symm
  rcases diff.lt_or_gt with h|h
  · exact ⟨_,_,ok i j,ok j i,nz i j,h,bound j i eq.symm⟩
  · exact ⟨_,_,ok j i,ok i j,nz j i,h,bound i j eq⟩

lemma cover_factor {u v : ℕ} (hu : 0 < u) (lt : u < v) :
    ∃ N : ℕ, 401 * u^N ≤ v^N := by
  have bern (n : ℕ) : (u+n)*u^n ≤ u*v^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := Nat.mul_le_mul ih (show u+1 ≤ v from lt)
      rw [pow_succ, pow_succ]
      nlinarith only [h, Nat.zero_le (n*u^n)]
  refine ⟨400*u, Nat.le_of_mul_le_mul_left ?_ hu⟩
  calc
    u * (401 * u^(400*u)) = (u+400*u) * u^(400*u) := by ring
    _ ≤ _ := bern _

open Filter

/-- One-sided asymptotic comparison is closed under composition. -/
lemma combine (S : ℕ → ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (A : ∀ j : ℕ, 0 < j → ∀ᶠ x : ℕ in atTop, j*(a*S x) ≤ j*S (a*x)+x)
    (B : ∀ j : ℕ, 0 < j → ∀ᶠ x : ℕ in atTop, j*(b*S x) ≤ j*S (b*x)+x) :
    ∀ j : ℕ, 0 < j → ∀ᶠ x : ℕ in atTop, j*(a*b*S x) ≤ j*S (a*b*x)+x := by
  intro j hj
  obtain ⟨N,hN⟩ := eventually_atTop.mp (A (2*j*b) (by positivity))
  filter_upwards [eventually_ge_atTop N, B (2*j*a) (by positivity)] with x hx hB
  have hA := hN (b*x) (hx.trans (Nat.le_mul_of_pos_left x hb))
  have hA' : 2*j*(a*S (b*x)) ≤ 2*j*S (a*b*x)+x := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [mul_assoc a b x]
    nlinarith only [hA]
  nlinarith only [hA', hB]

/-- A bounded factor to a future reset and two dilation inequalities suffice.
    No lower estimate for S is needed. -/
theorem transfer (S : ℕ → ℕ)
    (reset : ∀ z : ℕ, 0 < z → ∃ y : ℕ, z < y ∧ y ≤ 401*z ∧ ∀ t < y, S t < y)
    (A : ∀ j : ℕ, 0 < j → ∀ᶠ x : ℕ in atTop, j*(2*S x) ≤ j*S (2*x)+x)
    (B : ∀ j : ℕ, 0 < j → ∀ᶠ x : ℕ in atTop, j*(3*S x) ≤ j*S (3*x)+x) :
    ∀ j : ℕ, 0 < j → ∀ᶠ x : ℕ in atTop, j*S x ≤ (j+1)*x := by
  let P (a : ℕ) := 0 < a ∧ ∀ j : ℕ, 0 < j → ∀ᶠ x : ℕ in atTop,
    j*(a*S x) ≤ j*S (a*x)+x
  have mul (a b : ℕ) (ha : P a) (hb : P b) : P (a*b) :=
    ⟨Nat.mul_pos ha.1 hb.1, combine S ha.1 hb.1 ha.2 hb.2⟩
  have one : P 1 := ⟨by decide, fun _ _ => Eventually.of_forall fun x => by simp⟩
  have pc (a : ℕ) (ha : P a) (n : ℕ) : P (a^n) := by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ]; exact mul _ _ ih ha
  intro j hj
  obtain ⟨u,v,pu,pv,hu,lt,ratio⟩ :=
    close_scales P mul one ⟨by decide,A⟩ ⟨by decide,B⟩ (2*j) (by positivity)
  obtain ⟨N,wide⟩ := cover_factor hu lt
  let w (i : ℕ) := u^(N-i)*v^i
  have pw (i : ℕ) : P (w i) := mul _ _ (pc u pu _) (pc v pv _)
  have mesh (i : ℕ) (hi : i < N) : 2*j*w (i+1) ≤ (2*j+1)*w i := by
    dsimp only [w]
    rw [show N-i = N-(i+1)+1 by omega, pow_succ u, pow_succ v]
    nlinarith only [Nat.mul_le_mul_right (u^(N-(i+1))*v^i) ratio]
  have all : ∀ᶠ x : ℕ in atTop, ∀ i ∈ Finset.range N,
      2*j*(w i*S x) ≤ 2*j*S (w i*x)+x :=
    (eventually_all_finset _).mpr fun i _ => (pw i).2 _ (by positivity)
  filter_upwards [all, eventually_gt_atTop 0] with x hx xpos
  obtain ⟨y,lo,hi,below⟩ := reset (u^N*x) (by positivity)
  have first : w 0*x < y := by simpa [w] using lo
  have last : y ≤ w N*x := by
    have endBound : y ≤ v^N*x := by
      rw [← mul_assoc] at hi
      exact hi.trans (Nat.mul_le_mul_right x wide)
    simpa [w] using endBound
  obtain ⟨i,hiN,left,right⟩ : ∃ i < N, w i*x < y ∧ y ≤ w (i+1)*x := by
    have aux (n : ℕ) (hn : y ≤ w n*x) : ∃ i < n, w i*x < y ∧ y ≤ w (i+1)*x := by
      induction n with
      | zero => exact (first.not_ge hn).elim
      | succ n ih =>
        rcases lt_or_ge (w n*x) y with h|h
        · exact ⟨n,Nat.lt_succ_self _,h,hn⟩
        · obtain ⟨i,hi,hh⟩ := ih h
          exact ⟨i,by omega,hh⟩
    exact aux N last
  have localBound := hx i (Finset.mem_range.mpr hiN)
  have small := Nat.mul_le_mul_left (2*j) ((below _ left).le.trans right)
  have factor := Nat.mul_le_mul_right x (mesh i hiN)
  have slack := Nat.le_mul_of_pos_left x (pw i).1
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*w i from Nat.mul_pos (by decide) (pw i).1)
  nlinarith only [localBound, small, factor, slack]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dea2736a9d0db0c78c0012b7200f3ed937254fbd/reductions/Erdos954.erdos_954.variants.upper.R1.lean#L41-L177 (via LTS Wiki)
-- The recursion and next-term estimates of @LordMike.
lemma rosenAux_succ_of_ne (k i : ℕ) (h : i ≠ k + 2) : rosenAux (k + 1) i = rosenAux k i := by
  show (if i = k + 2 then _ else rosenAux k i) = rosenAux k i
  rw [if_neg h]

lemma rosenAux_stable : ∀ k i : ℕ, i ≤ k + 1 → rosenAux k i = rosen i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · rfl
    · show rosenAux 0 1 = rosenAux (0 + 1) 1
      rw [rosenAux_succ_of_ne 0 1 (by omega)]
  | succ k ih =>
    intro i hi
    by_cases h : i = k + 2
    · subst h
      show rosenAux (k + 1) (k + 2) = rosenAux (k + 1 + 1) (k + 2)
      rw [rosenAux_succ_of_ne (k + 1) (k + 2) (by omega)]
    · exact (rosenAux_succ_of_ne k i h).trans (ih i (by omega))

lemma pairCount_congr {a b : ℕ → ℕ} {m : ℕ} (h : ∀ i, i ≤ m → a i = b i) (n : ℕ) :
    pairCount a m n = pairCount b m n := by
  unfold pairCount
  apply congrArg
  apply Finset.filter_congr
  intro p hp
  simp only [Finset.mem_product, Finset.mem_range] at hp
  rw [h p.1 (by omega), h p.2 (by omega)]

lemma rosen_add_two (k : ℕ) :
    rosen (k + 2) = sInf {n : ℕ | pairCount rosen (k + 1) n < n} := by
  rw [← rosenAux_stable (k + 1) (k + 2) (by omega)]
  show (if k + 2 = k + 2 then _ else rosenAux k (k + 2)) = _
  rw [if_pos rfl]
  simp only [pairCount_congr (rosenAux_stable k)]

lemma pairCount_le_sq (a : ℕ → ℕ) (m n : ℕ) : pairCount a m n ≤ (m + 1) * (m + 1) := by
  unfold pairCount
  refine (Finset.card_filter_le _ _).trans ?_
  simp [Finset.card_product]

lemma pairCount_mono (a : ℕ → ℕ) (m : ℕ) {n n' : ℕ} (h : n ≤ n') :
    pairCount a m n ≤ pairCount a m n' := by
  unfold pairCount
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans h⟩

lemma pairCount_le_succ (a : ℕ → ℕ) (m n : ℕ) : pairCount a m n ≤ pairCount a (m + 1) n := by
  unfold pairCount
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
  exact ⟨⟨by omega, by omega⟩, hp.2⟩

/-- The new pair `(0, m + 1)` is counted as soon as `a (m + 1) ≤ n`. -/
lemma pairCount_succ_ge (a : ℕ → ℕ) (m n : ℕ) (h0 : a 0 = 0) (h : a (m + 1) ≤ n) :
    pairCount a m n + 1 ≤ pairCount a (m + 1) n := by
  unfold pairCount
  rw [← Finset.card_insert_of_notMem (a := ((0 : ℕ), m + 1)) (by simp)]
  apply Finset.card_le_card
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · simp [h0, h]
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    exact ⟨⟨by omega, by omega⟩, hp.2⟩

/-- The defining property of `rosen (k + 2)`. -/
lemma rosen_spec (k : ℕ) : pairCount rosen (k + 1) (rosen (k + 2)) < rosen (k + 2) := by
  have hne : {n : ℕ | pairCount rosen (k + 1) n < n}.Nonempty :=
    ⟨(k + 1 + 1) * (k + 1 + 1) + 1,
      Nat.lt_succ_of_le (pairCount_le_sq rosen (k + 1) ((k + 1 + 1) * (k + 1 + 1) + 1))⟩
  have := Nat.sInf_mem hne
  rw [← rosen_add_two] at this
  exact this

/-- Minimality of `rosen (k + 2)`. -/
lemma rosen_min (k n : ℕ) (h : n < rosen (k + 2)) : n ≤ pairCount rosen (k + 1) n := by
  rw [rosen_add_two] at h
  have := Nat.notMem_of_lt_sInf h
  simpa using this

lemma le_pairCount_of_le (k n : ℕ) (h : n ≤ rosen (k + 2)) :
    n ≤ pairCount rosen (k + 2) n := by
  rcases Nat.lt_or_ge n (rosen (k + 2)) with hlt | hge
  · exact (rosen_min k n hlt).trans (pairCount_le_succ rosen (k + 1) n)
  · rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact Nat.zero_le _
    · have h1 := rosen_min k (n - 1) (by omega)
      have h2 := pairCount_mono rosen (k + 1) (Nat.sub_le n 1)
      have h3 : pairCount rosen (k + 1) n + 1 ≤ pairCount rosen (k + 2) n :=
        pairCount_succ_ge rosen (k + 1) n rosen_zero hge
      omega

lemma rosen_lt_succ (k : ℕ) : rosen k < rosen (k + 1) := by
  rcases k with _ | _ | k
  · rw [rosen_zero, rosen_one]
    exact Nat.zero_lt_one
  · rw [rosen_one, rosen_two]
    norm_num
  · by_contra hcon
    exact absurd (le_pairCount_of_le k (rosen (k + 3)) (not_lt.mp hcon))
      (not_le.mpr (rosen_spec (k + 1)))

lemma rosen_strictMono : StrictMono rosen := strictMono_nat_of_lt_succ rosen_lt_succ

/-- Below `rosen (k + 2)` the number of solutions is less than `rosen (k + 2)`. -/
lemma solutionCount_lt (x k : ℕ) (h : x < rosen (k + 2)) : solutionCount x < rosen (k + 2) := by
  have h1 : solutionCount x ≤ pairCount rosen (k + 1) x := by
    unfold solutionCount pairCount
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    obtain ⟨_, h12, hpos, hsum⟩ := hp
    have h2 : rosen p.2 < rosen (k + 2) := by omega
    have h3 := rosen_strictMono.lt_iff_lt.mp h2
    exact ⟨⟨by omega, by omega⟩, h12, hpos, hsum⟩
  exact h1.trans_lt ((pairCount_mono rosen (k + 1) h.le).trans_lt (rosen_spec k))

/-- Every large `x` lies in a gap `[rosen (j + 1), rosen (j + 2))` with `j` large. -/
lemma exists_index (x K : ℕ) (hx : rosen (K + 1) ≤ x) :
    ∃ j, K ≤ j ∧ rosen (j + 1) ≤ x ∧ x < rosen (j + 2) := by
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.findGreatest (fun j => rosen j ≤ x) x := ⟨_, rfl⟩
  have hKx : K + 1 ≤ x := rosen_strictMono.le_apply.trans hx
  have hk1 : K + 1 ≤ k := hk ▸ Nat.le_findGreatest (P := fun j => rosen j ≤ x) hKx hx
  have hkx : rosen k ≤ x := hk ▸ Nat.findGreatest_spec (P := fun j => rosen j ≤ x) hKx hx
  have hlt : x < rosen (k + 1) := by
    by_contra hcon
    have hle : rosen (k + 1) ≤ x := not_lt.mp hcon
    have hk1x : k + 1 ≤ x := rosen_strictMono.le_apply.trans hle
    have := Nat.le_findGreatest (P := fun j => rosen j ≤ x) hk1x hle
    omega
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact ⟨j, by omega, hkx, hlt⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dea2736a9d0db0c78c0012b7200f3ed937254fbd/proofs/Erdos954.erdos_954.variants.upper.R1.H1.lean#L16-L132 (via LTS Wiki)
-- Localize the interval-counting proof of the quadratic estimate.
set_option maxHeartbeats 1600000 in
lemma resets (z : ℕ) (hz : 0 < z) :
    ∃ y : ℕ, z < y ∧ y ≤ 401*z ∧ ∀ t < y, solutionCount t < y := by
  let pairs (n x : ℕ) :=
    (range (n + 1) ×ˢ range (n + 1)).filter
      fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ x

  have memPairs {n x : ℕ} {p : ℕ × ℕ} :
      p ∈ pairs n x ↔ p.1 ≤ n ∧ p.2 ≤ n ∧ p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧
        rosen p.1 + rosen p.2 ≤ x := by
    simp [pairs, and_assoc]

  have pairsMonoIndex {m n x : ℕ} (h : m ≤ n) : pairs m x ⊆ pairs n x := by
    intro p hp
    obtain ⟨h₀, h₁, h₂⟩ := memPairs.mp hp
    exact memPairs.mpr ⟨h₀.trans h, h₁.trans h, h₂⟩

  have pairsMonoSum {n x y : ℕ} (h : x ≤ y) : pairs n x ⊆ pairs n y := by
    intro p hp
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := memPairs.mp hp
    exact memPairs.mpr ⟨h₀, h₁, h₂, h₃, h₄.trans h⟩

  have rosenUpper (r : ℕ) : rosen r ≤ r ^ 2 + 1 := by
    rcases r with _ | _ | k
    · simp [rosen_zero]
    · simp [rosen_one]
    rw [rosen_add_two]
    apply Nat.sInf_le
    apply Nat.lt_succ_of_le
    simpa only [← pow_two] using pairCount_le_sq rosen (k + 1) ((k + 2) ^ 2 + 1)

  have pairCountAtMost {n : ℕ} (hn : 2 ≤ n) :
      (pairs n (rosen n)).card ≤ rosen n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hsub : pairs (k + 2) (rosen (k + 2)) ⊆
        insert (0, k + 2) (pairs (k + 1) (rosen (k + 2))) := by
      intro p hp
      obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := memPairs.mp hp
      by_cases h : p.2 = k + 2
      · rw [h] at h₄
        have hz : rosen p.1 = rosen 0 := by rw [rosen_zero]; omega
        exact mem_insert.mpr (Or.inl (Prod.ext (rosen_strictMono.injective hz) h))
      · exact mem_insert_of_mem (memPairs.mpr ⟨by omega, by omega, h₂, h₃, h₄⟩)
    have h₀ := card_le_card hsub
    have h₁ := card_insert_le (a := (0, k + 2)) (s := pairs (k + 1) (rosen (k + 2)))
    have h₂ := rosen_spec k
    change (pairs (k + 1) (rosen (k + 2))).card < rosen (k + 2) at h₂
    omega

  have pairCountAtLeast {m n : ℕ} (hmn : m ≤ n) :
      rosen m ≤ (pairs n (rosen m)).card := by
    apply le_trans _ (card_le_card (pairsMonoIndex hmn))
    rcases m with _ | _ | k
    · simp [rosen_zero]
    · rw [rosen_one]
      exact card_pos.mpr ⟨(0, 1), by simp [pairs, rosen_zero, rosen_one]⟩
    exact le_pairCount_of_le k (rosen (k + 2)) le_rfl

  have pairsInGap {m n : ℕ} (hmn : m ≤ n) (hn : 2 ≤ n) :
      (pairs n (rosen n) \ pairs n (rosen m)).card ≤ rosen n - rosen m := by
    rw [card_sdiff_of_subset (pairsMonoSum (rosen_strictMono.monotone hmn))]
    have h₀ := pairCountAtMost hn
    have h₁ := pairCountAtLeast hmn
    omega

  have allGaps (M : ℕ) : ∀ n : ℕ, M ≤ n →
      M ^ 2 ≤ 100 * (rosen n - rosen (n - M)) := by
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro n hn
      by_cases hM : M ≤ 100
      · have hs := rosen_strictMono.add_le_nat M (n - M)
        rw [Nat.add_sub_of_le hn] at hs
        rw [pow_two]
        apply Nat.mul_le_mul hM
        omega
      let r := M / 22
      let h := M / 2
      have hr : 4 ≤ r := by dsimp [r]; omega
      have hfit : 10 * r + 2 ≤ h := by dsimp [r, h]; omega
      have hsmall : h < M := by dsimp [h]; omega
      have hgap := ih h hsmall n (hsmall.le.trans hn)
      have hsq := Nat.pow_le_pow_left hfit 2
      have hcalc : 100 * (r ^ 2 + 1) ≤ (10 * r + 2) ^ 2 := by nlinarith
      have hroom₀ := ((Nat.mul_le_mul_left 100 (rosenUpper r)).trans hcalc).trans (hsq.trans hgap)
      have hroom : rosen r ≤ rosen n - rosen (n - h) := by omega
      have hsum : rosen r + rosen (n - h) ≤ rosen n := by
        have hz := rosen_strictMono.monotone (Nat.sub_le n h)
        omega
      let S := Icc 1 r ×ˢ Icc (n - M + r + 1) (n - h)
      have hsub : S ⊆ pairs n (rosen n) \ pairs n (rosen (n - M)) := by
        intro p hp
        change p ∈ Icc 1 r ×ˢ Icc (n - M + r + 1) (n - h) at hp
        obtain ⟨ha, hb⟩ := mem_product.mp hp
        obtain ⟨hp₀, hp₁⟩ := mem_Icc.mp ha
        obtain ⟨hp₂, hp₃⟩ := mem_Icc.mp hb
        have h₀ := rosen_strictMono.monotone hp₁
        have h₁ := rosen_strictMono.monotone hp₃
        have h₂ : rosen (n - M) < rosen p.2 := rosen_strictMono (by omega)
        refine mem_sdiff.mpr ⟨memPairs.mpr ⟨by omega, by omega, by omega,
          by omega, by omega⟩, ?_⟩
        intro hp'
        have := (memPairs.mp hp').2.2.2.2
        omega
      have hc : S.card = r * (M - h - r) := by
        have h₁ : n - h + 1 - (n - M + r + 1) = M - h - r := by dsimp [r, h]; omega
        simp only [S, card_product, Nat.card_Icc, Nat.add_sub_cancel, h₁]
      have hcount := (card_le_card hsub).trans (pairsInGap (Nat.sub_le n M) (by omega))
      rw [hc] at hcount
      have hrM : M ≤ 30 * r := by dsimp [r]; omega
      have hhM : M ≤ 3 * (M - h - r) := by dsimp [h, r]; omega
      have hprod := Nat.mul_le_mul hrM hhM
      calc
        M ^ 2 ≤ 90 * (r * (M - h - r)) := by
          rw [pow_two]
          calc
            _ ≤ (30 * r) * (3 * (M - h - r)) := hprod
            _ = _ := by ring
        _ ≤ 100 * (rosen n - rosen (n - M)) := by
          exact Nat.mul_le_mul (by decide) hcount

  obtain ⟨k,_,le,lt⟩ := exists_index z 0 (by rw [rosen_one]; exact hz)
  refine ⟨rosen (k+2),lt,?_,fun t ht => solutionCount_lt t k ht⟩
  have growth : (k+1)^2 ≤ 100*rosen (k+1) := by
    simpa [rosen_zero] using allGaps (k+1) (k+1) le_rfl
  have factor : (k+2)^2 ≤ 4*(k+1)^2 := by nlinarith
  have upper := rosenUpper (k+2)
  omega

theorem main : H1 → H2 → OMA.R_Erdos954_erdos_954_variants_upper_R2.H2 :=
  fun h₂ h₃ => transfer solutionCount resets h₂ h₃

end OMA.R_Erdos954_erdos_954_variants_upper_R2_H2_R1
