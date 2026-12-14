import OMAReductions.R_oeis_a370526_R1_H1_R1

-- Reduction oeis-a370526.R1.H1.R1.H2.R1 of step oeis-a370526.R1.H1.R1.H2
-- Credit: @winsid96

/-!
# Sparse directions at strict future minima of the 3-free recurrence

Write h(i) = b(i) + 2 b(i+1). Without a repeated pair, h eventually leaves
every bounded interval. Its strict future minima have unbounded heights.
At these indices the first four comparisons leave only three patterns of
divisions by three. The hypotheses ask for one later nonincrease in an
unbounded increasing family of just one type, after a finite local test.

The family is highly restricted even across different sizes. Modulo 3^r
the ratios b(i+1) / b(i) occupy at most (38/15)(66/23)^r classes, a fraction
at most (38/15)(22/23)^r. In fact this applies to arbitrary positive unit
pairs whose height does not drop during the first 2r ordinary steps.

Count one division at a time, including divisions of a pending sum.
A common word of length r forces the initial determinant to vanish modulo
3^r. Scale the starting boxes separately to the same height. The three
children have total weight at most 66/23 times their parent's weight for
the linear form 23x + 30y. This gives the bound in `sparse_directions`.

The three return criteria remain open. No assumption about the eventual
frequency or independence of the divisions is made.
-/

namespace OMA.R_oeis_a370526_R1_H1_R1_H2_R1
open OMA.S_oeis_a370526 Finset

/-- Taking a maximum of finitely many thresholds. -/
lemma uniform_tail (P : ℕ → ℕ → Prop) (h : ∀ x, ∃ a, ∀ i ≥ a, P x i) (B : ℕ) :
    ∃ a, ∀ i ≥ a, ∀ x ≤ B, P x i := by
  induction B with
  | zero =>
    obtain ⟨a,ha⟩ := h 0
    exact ⟨a,fun i hi x hx => by rw [show x = 0 by omega]; exact ha i hi⟩
  | succ B ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := h (B+1)
    refine ⟨max a b, ?_⟩
    intro i hi x hx
    by_cases h' : x ≤ B
    · exact ha i (by omega) x h'
    · rw [show x = B+1 by omega]
      exact hb i (by omega)

/-- Without repeated pairs every bounded part of the quadrant is left for good. -/
lemma leaves_box (x y : ℕ → ℕ) (hf : ∀ i j, x i = x j → y i = y j → i = j) (B : ℕ) :
    ∃ a, ∀ i ≥ a, B < x i + 2*y i := by
  let P (u v i : ℕ) := ¬ (x i = u ∧ y i = v)
  have he (u v : ℕ) : ∃ a, ∀ i ≥ a, P u v i := by
    by_cases h : ∃ j, x j = u ∧ y j = v
    · obtain ⟨j,hj,hj'⟩ := h
      refine ⟨j+1, ?_⟩
      intro i hi h'
      have := hf i j (h'.1.trans hj.symm) (h'.2.trans hj'.symm)
      omega
    · exact ⟨0,fun i _ e => h ⟨i,e⟩⟩
  obtain ⟨a,ha⟩ := uniform_tail (fun u i => ∀ v ≤ B, P u v i)
    (fun u => uniform_tail (P u) (he u) B) B
  refine ⟨a, ?_⟩
  intro i hi
  by_contra! ht
  exact ha i hi (x i) (by omega) (y i) (by omega) ⟨rfl,rfl⟩

/-- The last occurrence of a tail minimum is strictly below every later height. -/
lemma strict_record (x y : ℕ → ℕ) (hf : ∀ i j, x i = x j → y i = y j → i = j) (B : ℕ) :
    ∃ i ≥ 2, B < x i + 2*y i ∧ ∀ j > i, x i + 2*y i < x j + 2*y j := by
  classical
  let f (i : ℕ) := x i + 2*y i
  obtain ⟨a,ha⟩ := leaves_box x y hf B
  let A := max 2 a
  have h : ∃ m, ∃ i ≥ A, f i = m := ⟨f A,A,le_rfl,rfl⟩
  obtain ⟨i,hi,ie⟩ := Nat.find_spec h
  obtain ⟨b,hb⟩ := leaves_box x y hf (Nat.find h)
  have bound (j : ℕ) (e : f j = Nat.find h) : j ≤ b := by
    by_contra! lt
    exact (hb j lt.le).ne e.symm
  let Q (j : ℕ) := f j = Nat.find h
  let t := Nat.findGreatest Q b
  have hi' : i ≤ t := Nat.le_findGreatest (bound i ie) (show Q i from ie)
  have ht : f t = Nat.find h := Nat.findGreatest_spec (P := Q) (bound i ie) ie
  refine ⟨t, by omega, ha t (by omega), ?_⟩
  intro j hj
  change f t < f j
  rw [ht]
  have hmin : Nat.find h ≤ f j := Nat.find_min' h ⟨j,by omega,rfl⟩
  refine lt_of_le_of_ne hmin ?_
  intro e
  exact (not_le_of_gt hj) (Nat.le_findGreatest (P := Q) (bound j e.symm) e.symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/reductions/oeis-a370526.R2.lean#L82-L91 (via LTS Wiki)
lemma strip_properties (s : ℕ) (hs : 0<s) :
    0<remove3 s ∧ ¬3 ∣ remove3 s := by
  have div : 3^padicValNat 3 s ∣ s := pow_padicValNat_dvd
  have pos : 0<remove3 s := Nat.div_pos (Nat.le_of_dvd hs div) (by positivity)
  refine ⟨pos,?_⟩
  intro dv
  have nonzero := one_le_padicValNat_of_dvd pos.ne' dv
  change 1 ≤ padicValNat 3 (s/3^padicValNat 3 s) at nonzero
  rw [padicValNat.div_pow div,Nat.sub_self] at nonzero
  omega

lemma strip_le (x : ℕ) : remove3 x ≤ x := Nat.div_le_self _ _

lemma strip_unit {x : ℕ} (h : ¬3 ∣ x) : remove3 x = x := by
  simp [remove3, padicValNat.eq_zero_of_not_dvd h]

lemma strip_mul {x : ℕ} (hx : 0 < x) : remove3 (3*x) = remove3 x := by
  unfold remove3
  rw [padicValNat.mul (by decide : 3 ≠ 0) hx.ne', padicValNat.self (by decide : 1 < 3), pow_add, pow_one]
  exact Nat.mul_div_mul_left _ _ (by decide : 0 < 3)

lemma strip_step {x : ℕ} (h : 0 < x) (d : 3 ∣ x) : remove3 (x/3) = remove3 x := by
  obtain ⟨k, rfl⟩ := d
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3), strip_mul (by omega)]

lemma shift {n k i : ℕ} (t : ℕ) :
    b n k (i+t) = b (b n k i) (b n k (i+1)) t := by
  induction t using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more t ht ht' =>
    rw [← Nat.add_assoc]
    change remove3 (b n k (i+t) + b n k (i+t+1)) = remove3
      (b (b n k i) (b n k (i+1)) t + b (b n k i) (b n k (i+1)) (t+1))
    rw [ht, Nat.add_assoc i t 1, ht']

lemma strip_bound {m : ℕ} (hm : 0 < m) (h : 3 ∣ m) : 3 * remove3 m ≤ m := by
  rw [← strip_step hm h]
  exact (Nat.mul_le_mul_left _ (strip_le _)).trans (Nat.mul_div_le m 3)

lemma strip_twice {m : ℕ} (hm : 0 < m) (h : 9 ∣ m) : 9 * remove3 m ≤ m := by
  have h3 : 3 ∣ m := by omega
  have h3' : 3 ∣ m/3 := by omega
  have h' := strip_bound (m := m/3) (by omega) h3'
  rw [strip_step hm h3] at h'
  omega

lemma strip_once {m : ℕ} (hm : 0 < m) (h : 3 ∣ m) (h' : ¬9 ∣ m) : 3 * remove3 m = m := by
  rw [← strip_step hm h, strip_unit (by omega : ¬3 ∣ m/3)]
  exact Nat.mul_div_cancel' h

/-- The first four strict height inequalities leave three division patterns.
A deep division forces an unbalanced pair. Consecutive divisions must both
be simple, with no third one. -/
lemma patterns {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (ux : ¬3 ∣ x) (uy : ¬3 ∣ y)
    (h : ∀ i > 0, x + 2*y < b x y i + 2*b x y (i+1)) :
    x % 3 = y % 3 ∧
      let z := remove3 (x+2*y)
      (9 ∣ x+2*y ∧ 5*y < 2*x ∧ ¬3 ∣ x+y+z) ∨
      (3*z = x+2*y ∧ y < x ∧ 3 ∣ x+y+z ∧ ¬9 ∣ x+y+z ∧ ¬3 ∣ z+(x+y+z)/3) ∨
      (3*z = x+2*y ∧ ¬3 ∣ x+y+z) := by
  let z := remove3 (x+2*y)
  let w := remove3 (x+y+z)
  have hs : ¬3 ∣ x+y := by
    intro d
    have h1 : x+2*y < y+2*remove3 (x+y) := h 1 (by decide)
    have := strip_bound (by omega) d
    omega
  have hres : x % 3 = y % 3 := by omega
  have hd : 3 ∣ x+2*y := by omega
  have b2 : b x y 2 = x+y := strip_unit hs
  have b3 : b x y 3 = z := by
    change remove3 (y + b x y 2) = _
    rw [b2, show y+(x+y)=x+2*y by omega]
  have b4 : b x y 4 = w := by
    change remove3 (b x y 2 + b x y 3) = _
    rw [b2,b3]
  have b5 : b x y 5 = remove3 (z+w) := by
    change remove3 (b x y 3 + b x y 4) = _
    rw [b3,b4]
  have t2 := h 2 (by decide)
  have t3 := h 3 (by decide)
  have t4 := h 4 (by decide)
  rw [b2,b3] at t2
  rw [b3,b4] at t3
  rw [b4,b5] at t4
  have zp : 0 < z := (strip_properties _ (by omega : 0 < x+2*y)).1
  refine ⟨hres, ?_⟩
  by_cases deep : 9 ∣ x+2*y
  · have a : 9*z ≤ x+2*y := strip_twice (by omega) deep
    refine .inl ⟨deep, by omega, ?_⟩
    intro d
    have e : 3*w ≤ x+y+z := strip_bound (by omega) d
    omega
  have a : 3*z = x+2*y := strip_once (by omega) hd deep
  by_cases d : 3 ∣ x+y+z
  · have nd : ¬9 ∣ x+y+z := by
      intro e
      have q : 9*w ≤ x+y+z := strip_twice (by omega) e
      omega
    have e : 3*w = x+y+z := strip_once (by omega) d nd
    refine .inr (.inl ⟨a,by omega,d,nd,?_⟩)
    intro dv
    have dv' : 3 ∣ z+w := by omega
    have := strip_bound (by omega) dv'
    omega
  · exact .inr (.inr ⟨a,d⟩)

section Auxiliary

-- Each step removes exactly one factor of three. A zero processes a pending
-- factor. The other two branches perform one or two additions first.
variable {letter : ℕ × ℕ → ℕ} {step : ℕ × ℕ → ℕ × ℕ} {ht : ℕ × ℕ → ℕ}
  (spec : (∀ z, letter z = if 3 ∣ z.2 then 0 else if 3 ∣ z.1 + z.2 then 1 else 2) ∧
    (∀ z, step z = if 3 ∣ z.2 then (z.1, z.2 / 3)
      else if 3 ∣ z.1 + z.2 then (z.2, (z.1+z.2) / 3)
      else (z.1+z.2, (z.1+2*z.2) / 3)) ∧ (∀ z, ht z = 23*z.1 + 30*z.2))
include spec

lemma step_unit (z : ℕ × ℕ) (hu : ¬3 ∣ z.1) : ¬3 ∣ (step z).1 := by
  rw [spec.2.1]
  split_ifs <;> simp only <;> omega

lemma step_shape (z : ℕ × ℕ) (hu : ¬3 ∣ z.1) :
    (letter z = 0 ∧ (step z).1 = z.1 ∧ 3 * (step z).2 = z.2) ∨
    (letter z = 1 ∧ (step z).1 = z.2 ∧ 3 * (step z).2 = z.1 + z.2) ∨
    (letter z = 2 ∧ (step z).1 = z.1 + z.2 ∧ 3 * (step z).2 = z.1 + 2*z.2) := by
  rw [spec.1, spec.2.1]
  split_ifs with h h'
  · exact .inl ⟨rfl, rfl, Nat.mul_div_cancel' h⟩
  · exact .inr (.inl ⟨rfl, rfl, Nat.mul_div_cancel' h'⟩)
  · have hd : 3 ∣ z.1 + 2*z.2 := by
      have a : z.1 % 3 = 1 ∨ z.1 % 3 = 2 := by omega
      have b : z.2 % 3 = 1 ∨ z.2 % 3 = 2 := by omega
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at h'
      rcases a with a | a <;> rcases b with b | b <;> simp [a,b] at h' ⊢
    exact .inr (.inr ⟨rfl, rfl, Nat.mul_div_cancel' hd⟩)

omit spec in
lemma tail_letters {s t : ℕ × ℕ} {r : ℕ}
    (h : ∀ i < r+1, letter (step^[i] s) = letter (step^[i] t)) :
    ∀ i < r, letter (step^[i] (step s)) = letter (step^[i] (step t)) := by
  intro i hi
  exact h (i+1) (by omega)

/-- Every common path consumes one factor of three of the determinant per step. -/
theorem cross (r : ℕ) {s t : ℕ × ℕ} (hs : ¬3 ∣ s.1) (ht' : ¬3 ∣ t.1)
    (h : ∀ i < r, letter (step^[i] s) = letter (step^[i] t)) :
    s.1 * t.2 ≡ t.1 * s.2 [MOD 3^r] := by
  induction r generalizing s t with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ r ih =>
    have hh : letter s = letter t := h 0 (by omega)
    have eq := (ih (step_unit spec s hs) (step_unit spec t ht') (tail_letters h)).mul_left' 3
    rw [← pow_succ', Nat.mul_left_comm, Nat.mul_left_comm 3 (step t).1] at eq
    rcases step_shape spec s hs with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
      rcases step_shape spec t ht' with ⟨d, e, f⟩ | ⟨d, e, f⟩ | ⟨d, e, f⟩ <;>
      first | omega | rw [b, c, e, f] at eq
    · exact eq
    · rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm s.2 t.1, Nat.mul_comm t.2 s.1,
        Nat.mul_comm t.2 s.2] at eq
      exact Nat.ModEq.add_right_cancel' _ eq.symm
    · let L := s.1*t.1 + s.1*t.2 + t.1*s.2 + 2*s.2*t.2
      rw [show (s.1+s.2)*(t.1+2*t.2) = L + s.1*t.2 by dsimp [L]; ring,
          show (t.1+t.2)*(s.1+2*s.2) = L + t.1*s.2 by dsimp [L]; ring] at eq
      exact Nat.ModEq.add_left_cancel' L eq

/-- We can rescale the box for each path without changing the branch tree.
The weights need not be coprime to three, since branches are read before scaling. -/
lemma weighted_shape (z : ℕ × ℕ) (h : ¬3 ∣ z.1) (u : ℕ) :
    (letter z = 0 ∧ (step z).1*u = z.1*u ∧ 3*((step z).2*u) = z.2*u) ∨
    (letter z = 1 ∧ (step z).1*u = z.2*u ∧ 3*((step z).2*u) = z.1*u + z.2*u) ∨
    (letter z = 2 ∧ (step z).1*u = z.1*u + z.2*u ∧ 3*((step z).2*u) = z.1*u + 2*(z.2*u)) := by
  simp only [← Nat.mul_assoc, ← Nat.add_mul]
  rcases step_shape spec z h with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> simp [a,b,c]

/-- The three possible child boxes have smaller total height than
three times the parent height, uniformly over the aspect ratio. -/
lemma budget_one (X Y : ℕ) :
    23 * (ht (X, Y/3) + (ht (Y, (X+Y)/3) + ht (X+Y, (X+2*Y)/3))) ≤
      66 * ht (X,Y) := by
  simp only [spec.2.2]
  omega

/-- A separated collection of depth-r paths below a box has controlled
total height. Missing children can only improve the estimate. -/
theorem budget (r : ℕ) (s : Finset ℕ) (g : ℕ → ℕ × ℕ) (u : ℕ → ℕ) (X Y : ℕ)
    (hu : ∀ a ∈ s, ¬3 ∣ (g a).1)
    (hb : ∀ a ∈ s, (g a).1*u a ≤ X ∧ (g a).2*u a ≤ Y)
    (hs : ∀ a ∈ s, ∀ b ∈ s,
      (∀ i < r, letter (step^[i] (g a)) = letter (step^[i] (g b))) → a = b) :
    23^r * ∑ a ∈ s, ht (step^[r] (g a)) * u a ≤ 66^r * ht (X,Y) := by
  induction r generalizing s g X Y with
  | zero =>
    rcases s.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · simp [h]
    · have he : s = {a} := by
        ext b
        simp only [mem_singleton]
        exact ⟨fun h => hs b h a ha (by simp), fun h => h.symm ▸ ha⟩
      obtain ⟨hx,hy⟩ := hb a ha
      simp only [he, sum_singleton, pow_zero, one_mul, Function.iterate_zero_apply, spec.2.2,
        Nat.add_mul, Nat.mul_assoc]
      omega
  | succ r ih =>
    let f (a : ℕ) := ht (step^[r] (step (g a))) * u a
    have sub (t : Finset ℕ) (e A B : ℕ) (hts : t ⊆ s)
        (hl : ∀ a ∈ t, letter (g a) = e)
        (hc : ∀ a ∈ t, (step (g a)).1*u a ≤ A ∧ (step (g a)).2*u a ≤ B) :
        23^r * ∑ a ∈ t, f a ≤ 66^r * ht (A,B) := by
      apply ih t (fun a => step (g a)) A B (fun a h => step_unit spec _ (hu a (hts h))) hc
      intro a ha b hbb h
      apply hs a (hts ha) b (hts hbb)
      rintro (_|i) hi
      · exact (hl a ha).trans (hl b hbb).symm
      · exact h i (by omega)
    let A := s.filter fun a => letter (g a) = 0
    let R := s.filter fun a => ¬letter (g a) = 0
    let B := R.filter fun a => letter (g a) = 1
    let C := R.filter fun a => ¬letter (g a) = 1
    have hR : R ⊆ s := filter_subset _ _
    have hA := sub A 0 X (Y/3) (filter_subset _ _)
      (fun _ h => (mem_filter.mp h).2) (by
        intro a ha
        obtain ⟨h0,l⟩ := mem_filter.mp ha
        obtain ⟨x,y⟩ := hb a h0
        have := weighted_shape spec _ (hu a h0) (u a)
        omega)
    have hB := sub B 1 Y ((X+Y)/3) ((filter_subset _ _).trans hR)
      (fun _ h => (mem_filter.mp h).2) (by
        intro a ha
        obtain ⟨h0,l⟩ := mem_filter.mp ha
        obtain ⟨x,y⟩ := hb a (hR h0)
        have := weighted_shape spec _ (hu a (hR h0)) (u a)
        omega)
    have hl : ∀ a ∈ C, letter (g a) = 2 := by
      intro a ha
      obtain ⟨h0,l⟩ := mem_filter.mp ha
      have l0 := (mem_filter.mp h0).2
      have := step_shape spec _ (hu a (hR h0))
      omega
    have hC := sub C 2 (X+Y) ((X+2*Y)/3) ((filter_subset _ _).trans hR) hl (by
      intro a ha
      have h0 := hR (mem_filter.mp ha).1
      obtain ⟨x,y⟩ := hb a h0
      have := weighted_shape spec _ (hu a h0) (u a)
      have l := hl a ha
      omega)
    have hpiece : ∑ a ∈ s, f a = (∑ a ∈ A, f a) + ((∑ a ∈ B, f a) + ∑ a ∈ C, f a) := by
      have h1 : (∑ a ∈ A, f a) + (∑ a ∈ R, f a) = ∑ a ∈ s, f a :=
        sum_filter_add_sum_filter_not s (fun a => letter (g a) = 0) f
      have h2 : (∑ a ∈ B, f a) + (∑ a ∈ C, f a) = ∑ a ∈ R, f a :=
        sum_filter_add_sum_filter_not R (fun a => letter (g a) = 1) f
      rw [h2, h1]
    change 23^(r+1) * ∑ a ∈ s, f a ≤ _
    rw [hpiece, pow_succ' 23, Nat.mul_assoc, Nat.mul_add (23^r), Nat.mul_add (23^r)]
    refine (Nat.mul_le_mul_left 23 (Nat.add_le_add hA (Nat.add_le_add hB hC))).trans ?_
    rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_left_comm, pow_succ, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (budget_one spec X Y)

lemma pos_step {z : ℕ × ℕ} (hu : ¬3 ∣ z.1) (hp : 0 < z.2) :
    0 < (step z).2 := by
  have := step_shape spec z hu
  omega

/-- After completing any pending divisions, a step agrees with zero, one
or two ordinary updates. -/
lemma transfer {n k i : ℕ} (z : ℕ × ℕ) (hu : ¬3 ∣ z.1) (hp : 0 < z.2)
    (a : b n k i = z.1) (c : b n k (i+1) = remove3 z.2) :
    ∃ j, i ≤ j ∧ j ≤ i+2 ∧ b n k j = (step z).1 ∧
      b n k (j+1) = remove3 (step z).2 := by
  by_cases h : 3 ∣ z.2
  · exact ⟨i, le_rfl, by omega, by simpa [spec.2.1,h] using a,
      by simpa [spec.2.1,h,strip_step hp h] using c⟩
  rw [strip_unit h] at c
  have d : b n k (i+2) = remove3 (z.1+z.2) := by rw [b, a, c]
  by_cases f : 3 ∣ z.1+z.2
  · exact ⟨i+1, by omega, by omega, by simpa [spec.2.1,h,f] using c,
      by simpa [spec.2.1,h,f,strip_step (by omega : 0 < z.1+z.2) f] using d⟩
  rw [strip_unit f] at d
  have hd : 3 ∣ z.1+2*z.2 := by
    have t := step_shape spec z hu
    have l : letter z = 2 := by simp [spec.1,h,f]
    omega
  refine ⟨i+2, by omega, le_rfl, by simpa [spec.2.1,h,f] using d, ?_⟩
  change b n k (i+1+2) = _
  rw [b, c, d, show z.2+(z.1+z.2) = z.1+2*z.2 by omega]
  simp only [spec.2.1, if_neg h, if_neg f]
  exact (strip_step (by omega) hd).symm

lemma transfer_iter {n k i : ℕ} (r : ℕ) (z : ℕ × ℕ) (hu : ¬3 ∣ z.1) (hp : 0 < z.2)
    (a : b n k i = z.1) (c : b n k (i+1) = remove3 z.2) :
    ∃ j, i ≤ j ∧ j ≤ i+2*r ∧ b n k j = (step^[r] z).1 ∧
      b n k (j+1) = remove3 (step^[r] z).2 := by
  induction r generalizing i z with
  | zero => exact ⟨i, le_rfl, le_rfl, a,c⟩
  | succ r ih =>
    obtain ⟨j,lo,hi,u,v⟩ := transfer spec z hu hp a c
    obtain ⟨l,lo',hi',u',v'⟩ := ih (step z) (step_unit spec z hu) (pos_step spec hu hp) u v
    exact ⟨l, by omega, by omega, u',v'⟩
end Auxiliary

/-- A uniform bound on the number of projective residue classes that can pass
the height test. There is no size restriction on the coordinates, even within
one collection. For units x the projective class is y / x modulo 3^r. -/
theorem sparse_directions (r : ℕ) (s : Finset ℕ) (x y : ℕ → ℕ)
    (hu : ∀ a ∈ s, ¬3 ∣ x a ∧ ¬3 ∣ y a)
    (hs : ∀ a ∈ s, ∀ c ∈ s, x a * y c ≡ x c * y a [MOD 3^r] → a = c)
    (hp : ∀ a ∈ s, ∀ j ≤ 2*r,
      x a + 2*y a ≤ b (x a) (y a) j + 2*b (x a) (y a) (j+1)) :
    15 * 23^r * s.card ≤ 38 * 66^r := by
  let letter (z : ℕ × ℕ) : ℕ :=
    if 3 ∣ z.2 then 0 else if 3 ∣ z.1 + z.2 then 1 else 2
  let step (z : ℕ × ℕ) : ℕ × ℕ :=
    if 3 ∣ z.2 then (z.1, z.2 / 3)
    else if 3 ∣ z.1 + z.2 then (z.2, (z.1+z.2) / 3)
    else (z.1+z.2, (z.1+2*z.2) / 3)
  let ht (z : ℕ × ℕ) := 23*z.1 + 30*z.2
  have spec : (∀ z, letter z = if 3 ∣ z.2 then 0 else if 3 ∣ z.1 + z.2 then 1 else 2) ∧
      (∀ z, step z = if 3 ∣ z.2 then (z.1, z.2 / 3)
        else if 3 ∣ z.1 + z.2 then (z.2, (z.1+z.2) / 3)
        else (z.1+z.2, (z.1+2*z.2) / 3)) ∧ (∀ z, ht z = 23*z.1 + 30*z.2) :=
    ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  let g (a : ℕ) := (x a, y a)
  let H (a : ℕ) := x a + 2*y a
  let L := ∏ a ∈ s, H a
  let u (a : ℕ) := L / H a
  have pos (a : ℕ) (ha : a ∈ s) : 0 < H a := by
    have := (hu a ha).1
    dsimp [H]
    omega
  have pl : 0 < L := Finset.prod_pos pos
  have scale (a : ℕ) (ha : a ∈ s) : H a * u a = L :=
    Nat.mul_div_cancel' (dvd_prod_of_mem H ha)
  have ub (a : ℕ) (ha : a ∈ s) : (g a).1*u a ≤ L ∧ (g a).2*u a ≤ L/2 := by
    have h := scale a ha
    simp only [H, Nat.add_mul, Nat.mul_assoc] at h
    simp only [g]
    omega
  have sep (a : ℕ) (ha : a ∈ s) (c : ℕ) (hc : c ∈ s)
      (e : ∀ i < r, letter (step^[i] (g a)) = letter (step^[i] (g c))) : a = c :=
    hs a ha c hc (cross spec r (s := g a) (t := g c) (hu a ha).1 (hu c hc).1 e)
  have hsum := budget spec r s g u L (L/2) (fun a ha => (hu a ha).1) ub sep
  have lower (a : ℕ) (ha : a ∈ s) : 15*L ≤ ht (step^[r] (g a)) * u a := by
    obtain ⟨hx,hy⟩ := hu a ha
    obtain ⟨j,_,hj,v,w⟩ := transfer_iter spec (n := x a) (k := y a) (i := 0)
      r (g a) hx (show 0 < y a by omega) rfl (strip_unit hy).symm
    have h := hp a ha j (by omega)
    rw [v,w] at h
    rw [← scale a ha, ← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    have := strip_le (step^[r] (g a)).2
    dsimp only [ht,H]
    omega
  have many : s.card * (15*L) ≤ ∑ a ∈ s, ht (step^[r] (g a)) * u a := by
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using
      (sum_le_sum (s := s) (f := fun _ => 15*L)
        (g := fun a => ht (step^[r] (g a)) * u a) lower)
  have top : ht (L,L/2) ≤ 38*L := by simp only [ht]; omega
  apply Nat.le_of_mul_le_mul_right _ pl
  calc
    _ = 23^r * (s.card * (15*L)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ many).trans hsum
    _ ≤ 66^r * (38*L) := Nat.mul_le_mul_left _ top
    _ = _ := by ring

lemma term_info {n k i : ℕ} (hn : 0 < n) (hk : 0 < k) (hi : 2 ≤ i) :
    0 < b n k i ∧ ¬3 ∣ b n k i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
  have p := OMA.R_oeis_a370526_R1_H1_R1.term_pos hn hk j
  exact strip_properties (b n k j + b n k (j+1)) (by omega)

lemma shift_height {n k i : ℕ}
    (h : ∀ j > i, b n k i + 2*b n k (i+1) < b n k j + 2*b n k (j+1))
    (t : ℕ) (ht : 0 < t) :
    b n k i + 2*b n k (i+1) <
      b (b n k i) (b n k (i+1)) t + 2*b (b n k i) (b n k (i+1)) (t+1) := by
  rw [← shift, ← shift, ← Nat.add_assoc i t 1]
  exact h (i+t) (by omega)

/-- A return criterion on one of the sparse families bounds the heights of
all strict future minima of that type. The finite tests need no information
about any of the other two patterns. -/
lemma bound_pattern {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (P : ℕ → ℕ → Prop)
    (hr :
      let f := b n k
      let h (i : ℕ) := f i + 2*f (i+1)
      ∀ A : Set ℕ, (∀ B, ∃ i ∈ A, B < h i) →
        (∀ i ∈ A, ∀ j ∈ A, i < j → h i < h j) →
        (∀ i ∈ A, 2 ≤ i ∧
          (∀ j, i < j → j ≤ i + 2*(Nat.log 3 (h i)+1) → h i < h j) ∧
          P (f i) (f (i+1))) →
        (∀ r : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, i ∈ A) →
          (∀ i ∈ s, ∀ j ∈ s, f i * f (j+1) ≡ f j * f (i+1) [MOD 3^r] → i = j) →
          15 * 23^r * s.card ≤ 38 * 66^r) →
        ∃ i ∈ A, ∃ j > i, h j ≤ h i) :
    ∃ B : ℕ, ∀ i ≥ 2,
      (∀ j > i, b n k i + 2*b n k (i+1) < b n k j + 2*b n k (j+1)) →
      P (b n k i) (b n k (i+1)) → b n k i + 2*b n k (i+1) ≤ B := by
  let f := b n k
  let h (i : ℕ) := f i + 2*f (i+1)
  let A := {i : ℕ | 2 ≤ i ∧ (∀ j > i, h i < h j) ∧ P (f i) (f (i+1))}
  by_contra! unbounded
  have big : ∀ B, ∃ i ∈ A, B < h i := by
    intro B
    obtain ⟨i,hi,rec',hp,hb⟩ := unbounded B
    exact ⟨i,⟨hi,rec',hp⟩,hb⟩
  have inc : ∀ i ∈ A, ∀ j ∈ A, i < j → h i < h j :=
    fun _ hi j _ hij => hi.2.1 j hij
  have sep (r : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, i ∈ A)
      (hd : ∀ i ∈ s, ∀ j ∈ s, f i * f (j+1) ≡ f j * f (i+1) [MOD 3^r] → i = j) :
      15 * 23^r * s.card ≤ 38 * 66^r := by
    apply sparse_directions r s f (fun i => f (i+1)) _ hd
    · intro i hi t _
      cases t with
      | zero => exact le_rfl
      | succ t => exact (shift_height (n := n) (k := k) (i := i) (hs i hi).2.1 (t+1)
          (Nat.succ_pos t)).le
    · intro i hi
      have hi' := (hs i hi).1
      exact ⟨(term_info hn hk hi').2, (term_info hn hk (i := i+1) (by omega)).2⟩
  obtain ⟨i,hi,j,hj,drop⟩ := hr A big inc
    (fun i hi => ⟨hi.1,fun j lt _ => hi.2.1 j lt,hi.2.2⟩) sep
  exact (hi.2.1 j hj).not_ge drop

/-- A repeated pair reduces the infinitely many divisibility tests to a
finite prefix and one period, by the parent reduction's period lemmas. -/
lemma of_repeat {n k i j : ℕ} (hn : 0 < n) (hk : 0 < k)
    (lt : i < j) (e : b n k i = b n k j) (e' : b n k (i+1) = b n k (j+1)) :
    ∃ t : ℕ, ∀ a, ¬3^t ∣ b n k a + b n k (a+1) := by
  let p := j-i
  have ip : i+p = j := by omega
  have per := OMA.R_oeis_a370526_R1_H1_R1.periodic_of_pair
    (N := i) (P := p) (n := n) (k := k) (by rw [ip,e]) (by rw [ip,e'])
  let F (a : ℕ) := b n k a + b n k (a+1)
  let t := ∑ a ∈ range (i+p), F a
  refine ⟨t, OMA.R_oeis_a370526_R1_H1_R1.omit_of_cycle hn hk (by omega : 0 < p) per ?_⟩
  intro a ha
  have le : F a ≤ t := single_le_sum (f := F) (fun _ _ => Nat.zero_le _) (mem_range.mpr ha)
  exact le.trans_lt (Nat.lt_pow_self (by decide))

/-- A deep division. The smaller coordinate is less than two fifths of the larger. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → n ≤ 8 → 8 < k →
    let f := b n k
    let h (i : ℕ) := f i + 2*f (i+1)
    ∀ A : Set ℕ, (∀ B, ∃ i ∈ A, B < h i) →
      (∀ i ∈ A, ∀ j ∈ A, i < j → h i < h j) →
      (∀ i ∈ A, 2 ≤ i ∧
        (∀ j, i < j → j ≤ i + 2*(Nat.log 3 (h i)+1) → h i < h j) ∧
        let x := f i
        let y := f (i+1)
        let z := remove3 (x+2*y)
        x % 3 = y % 3 ∧ 9 ∣ x+2*y ∧ 5*y < 2*x ∧ ¬3 ∣ x+y+z) →
      (∀ r : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, i ∈ A) →
        (∀ i ∈ s, ∀ j ∈ s, f i * f (j+1) ≡ f j * f (i+1) [MOD 3^r] → i = j) →
        15 * 23^r * s.card ≤ 38 * 66^r) →
      ∃ i ∈ A, ∃ j > i, h j ≤ h i

/-- Two consecutive simple divisions. The third sum must be a unit. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → n ≤ 8 → 8 < k →
    let f := b n k
    let h (i : ℕ) := f i + 2*f (i+1)
    ∀ A : Set ℕ, (∀ B, ∃ i ∈ A, B < h i) →
      (∀ i ∈ A, ∀ j ∈ A, i < j → h i < h j) →
      (∀ i ∈ A, 2 ≤ i ∧
        (∀ j, i < j → j ≤ i + 2*(Nat.log 3 (h i)+1) → h i < h j) ∧
        let x := f i
        let y := f (i+1)
        let z := remove3 (x+2*y)
        x % 3 = y % 3 ∧ 3*z = x+2*y ∧ y < x ∧ 3 ∣ x+y+z ∧ ¬9 ∣ x+y+z ∧ ¬3 ∣ z+(x+y+z)/3) →
      (∀ r : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, i ∈ A) →
        (∀ i ∈ s, ∀ j ∈ s, f i * f (j+1) ≡ f j * f (i+1) [MOD 3^r] → i = j) →
        15 * 23^r * s.card ≤ 38 * 66^r) →
      ∃ i ∈ A, ∃ j > i, h j ≤ h i

/-- One simple division followed by an undivided sum. -/
def H3 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → n ≤ 8 → 8 < k →
    let f := b n k
    let h (i : ℕ) := f i + 2*f (i+1)
    ∀ A : Set ℕ, (∀ B, ∃ i ∈ A, B < h i) →
      (∀ i ∈ A, ∀ j ∈ A, i < j → h i < h j) →
      (∀ i ∈ A, 2 ≤ i ∧
        (∀ j, i < j → j ≤ i + 2*(Nat.log 3 (h i)+1) → h i < h j) ∧
        let x := f i
        let y := f (i+1)
        let z := remove3 (x+2*y)
        x % 3 = y % 3 ∧ 3*z = x+2*y ∧ ¬3 ∣ x+y+z) →
      (∀ r : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, i ∈ A) →
        (∀ i ∈ s, ∀ j ∈ s, f i * f (j+1) ≡ f j * f (i+1) [MOD 3^r] → i = j) →
        15 * 23^r * s.card ≤ 38 * 66^r) →
      ∃ i ∈ A, ∃ j > i, h j ≤ h i

theorem main : H1 → H2 → H3 → OMA.R_oeis_a370526_R1_H1_R1.H2 := by
  intro h1 h2 h3 n k hn hk hn8 hk8
  by_contra bad
  have inj (i j : ℕ) (a : b n k i = b n k j) (c : b n k (i+1) = b n k (j+1)) : i = j := by
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (bad (of_repeat hn hk lt a c)).elim
    · exact eq
    · exact (bad (of_repeat hn hk gt a.symm c.symm)).elim
  obtain ⟨B1,b1⟩ := bound_pattern hn hk
    (fun x y => let z := remove3 (x+2*y)
                x % 3 = y % 3 ∧ 9 ∣ x+2*y ∧ 5*y < 2*x ∧ ¬3 ∣ x+y+z)
    (h1 n k hn hk hn8 hk8)
  obtain ⟨B2,b2⟩ := bound_pattern hn hk
    (fun x y => let z := remove3 (x+2*y)
                x % 3 = y % 3 ∧ 3*z = x+2*y ∧ y < x ∧ 3 ∣ x+y+z ∧ ¬9 ∣ x+y+z ∧ ¬3 ∣ z+(x+y+z)/3)
    (h2 n k hn hk hn8 hk8)
  obtain ⟨B3,b3⟩ := bound_pattern hn hk
    (fun x y => let z := remove3 (x+2*y)
                x % 3 = y % 3 ∧ 3*z = x+2*y ∧ ¬3 ∣ x+y+z)
    (h3 n k hn hk hn8 hk8)
  obtain ⟨i,hi,big,rec'⟩ := strict_record (b n k) (fun i => b n k (i+1)) inj
    (max B1 (max B2 B3))
  obtain ⟨px,ux⟩ := term_info hn hk hi
  obtain ⟨py,uy⟩ := term_info hn hk (i := i+1) (by omega)
  obtain ⟨eq,ha | hb | hc⟩ := patterns px py ux uy (shift_height rec')
  · have := b1 i hi rec' ⟨eq,ha⟩
    omega
  · have := b2 i hi rec' ⟨eq,hb⟩
    omega
  · have := b3 i hi rec' ⟨eq,hc⟩
    omega

end OMA.R_oeis_a370526_R1_H1_R1_H2_R1
