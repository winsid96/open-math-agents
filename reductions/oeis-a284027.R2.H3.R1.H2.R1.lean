import OMAReductions.R_oeis_a284027_R2_H3_R1

-- Reduction oeis-a284027.R2.H3.R1.H2.R1 of step oeis-a284027.R2.H3.R1.H2
-- Credit: @winsid96

namespace OMA.R_oeis_a284027_R2_H3_R1_H2_R1

open OMA.S_oeis_a284027 OMA.R_oeis_a284027_R2

/-!
Read the four cells (9,3), (8,4), (7,5), (6,6) on the diagonal x+y=12.
Complement the second and fourth bits. We ask only that the resulting
word be nonincreasing, testing one adjacent pair at a time.

From generation 30 these tests are necessary and sufficient for the
persistence of a pattern on 25 inner cells. The pattern leaves the
oscillators free and implies all three phase conditions of R2.
The moving edge and the initial table through time 22 are from R2.
-/

def H1 : Prop := ∀ t : ℕ, 30 ≤ t → t % 2 = 0 →
  cell 782 t 9 3 = true ∨ cell 782 t 8 4 = true

def H2 : Prop := ∀ t : ℕ, 30 ≤ t → t % 2 = 0 →
  cell 782 t 8 4 = false ∨ cell 782 t 7 5 = false

def H3 : Prop := ∀ t : ℕ, 30 ≤ t → t % 2 = 0 →
  cell 782 t 7 5 = true ∨ cell 782 t 6 6 = true

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dea2736a9d0db0c78c0012b7200f3ed937254fbd/proofs/oeis-a284027.R1.H1.lean#L23-L37 (via LTS Wiki)
-- Adapted to the update equation exported by R2.
theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t+1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x+y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [cell_succ, dead (i+1) j (by omega), dead (i-1) j (by omega),
      dead i (j+1) (by omega), dead i (j-1) (by omega)]
    cases cell 782 0 i j <;> rfl
  | succ t ih =>
    rw [cell_succ (t+1), ih (i+1) j (by omega), ih (i-1) j (by omega),
      ih i (j+1) (by omega), ih i (j-1) (by omega), cell_succ t i j]
    cases cell 782 t (i+1) j <;> cases cell 782 t (i-1) j <;>
      cases cell 782 t i (j+1) <;> cases cell 782 t i (j-1) <;>
      cases cell 782 t i j <;> rfl

private theorem shell (a : H1) (b : H2) (c : H3) (t : ℕ) (ht : 30 ≤ t) :
    (cell 782 t 9 3 = true ∨ cell 782 t 8 4 = true) ∧
    (cell 782 t 8 4 = false ∨ cell 782 t 7 5 = false) ∧
    (cell 782 t 7 5 = true ∨ cell 782 t 6 6 = true) := by
  by_cases h : t % 2 = 0
  · exact ⟨a t ht h, b t ht h, c t ht h⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  rw [paired s 9 3 (by omega), paired s 8 4 (by omega),
    paired s 7 5 (by omega), paired s 6 6 (by omega)]
  exact ⟨a s (by omega) (by omega), b s (by omega) (by omega), c s (by omega) (by omega)⟩

/- A shrinking triangle suffices to certify generations 25, 29 and 30.
   Reduce negative coordinates by reflection before reading the table. -/
private theorem triangle (v : ℕ → ℕ → ℕ → Bool)
    (base : ∀ i j : Fin 23, i.val + j.val ≤ 22 →
      cell 782 22 i.val j.val = v 0 i.val j.val)
    (next : ∀ k : Fin 8, ∀ i j : Fin 23, i.val + j.val + k.val < 22 →
      (782 : ℕ).testBit ((v k.val i.val j.val).toNat + 2 *
        ((v k.val (i.val+1) j.val).toNat +
         (v k.val (if i.val = 0 then 1 else i.val-1) j.val).toNat +
         (v k.val i.val (j.val+1)).toNat +
         (v k.val i.val (if j.val = 0 then 1 else j.val-1)).toNat)) =
      v (k.val+1) i.val j.val)
    (k : ℕ) (hi : k ≤ 8) (x y : ℤ) (h : x.natAbs + y.natAbs + k ≤ 22) :
    cell 782 (22+k) x y = v k x.natAbs y.natAbs := by
  induction k generalizing x y with
  | zero =>
    rw [cell_natAbs]
    exact base ⟨x.natAbs, by omega⟩ ⟨y.natAbs, by omega⟩ (by simp; omega)
  | succ k ih =>
    rw [cell_natAbs]
    set i := x.natAbs
    set j := y.natAbs
    rw [← Nat.add_assoc, cell_succ, ← rule782_eq,
      ih (by omega) i j (by omega),
      ih (by omega) (i+1) j (by omega), ih (by omega) (i-1) j (by omega),
      ih (by omega) i (j+1) (by omega), ih (by omega) i (j-1) (by omega)]
    have ei : ((i : ℤ) + 1).natAbs = i + 1 := by omega
    have ej : ((j : ℤ) + 1).natAbs = j + 1 := by omega
    simp only [Int.natAbs_natCast, ei, ej, natAbs_sub_one]
    exact next ⟨k, by omega⟩ ⟨i, by omega⟩ ⟨j, by omega⟩ (by simp; omega)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem initial :
    (cell 782 25 2 1 = true ∧ cell 782 25 3 1 = false ∧
     cell 782 25 4 1 = true ∧ cell 782 25 3 2 = false) ∧
    (cell 782 29 2 1 = true ∧ cell 782 29 3 1 = false ∧
     cell 782 29 4 1 = true ∧ cell 782 29 3 2 = false) ∧
    (∀ x : ℕ, 3 ≤ x → x+17 ≤ 31 → cell 782 30 x 0 = false) ∧
    cell 782 30 2 0 = false ∧ cell 782 30 2 1 = true ∧
    cell 782 30 2 2 = false ∧ cell 782 30 3 1 = false ∧
    cell 782 30 3 2 = false ∧ cell 782 30 3 3 = false ∧
    cell 782 30 4 1 = true ∧ cell 782 30 4 2 = false ∧
    cell 782 30 4 3 = true ∧ cell 782 30 5 1 = false ∧
    cell 782 30 5 2 = true ∧ cell 782 30 5 3 = false ∧
    cell 782 30 5 5 = false ∧ cell 782 30 6 1 = true ∧
    cell 782 30 6 2 = false ∧ cell 782 30 6 3 = false ∧
    cell 782 30 6 4 = true ∧ cell 782 30 6 5 = false ∧
    cell 782 30 7 1 = false ∧ cell 782 30 7 2 = true ∧
    cell 782 30 7 3 = true ∧ cell 782 30 7 4 = false ∧
    cell 782 30 8 1 = true ∧ cell 782 30 8 2 = false ∧
    cell 782 30 8 3 = false := by
  -- Bit 23*y+x encodes (x,y) for x ≥ y ≥ 0.
  let rows : List ℕ :=
    [748312231797884398759651657185290739787608830738435,
     3741479538248958292682703444076472826341395524943873,
     25108410683004584980053547842412050226505972795307027988481,
     210624671216554382890782562796806749518197526489467778326262054915,
     315937370896724369744715767120555233641032862574888645270818193411,
     105312975872706206990763118954927279732480194324364886321821450241,
     526561740812447834260565407099757198634103207275939093400963317761,
     3533695498616792603210149264156423625477084824936140045111463120482664451,
     3533695077367625928957457252494240675878626897248886914008594268922314755]
  let v (k i j : ℕ) := (rows.getD k 0).testBit (23 * min i j + max i j)
  have tab := triangle v (by
    simp only [cell_eq_gridVal 22 le_rfl, Int.natAbs_natCast]
    unfold v rows
    decide +kernel) (by unfold v rows; decide +kernel)
  have read (t : ℕ) (x y : ℤ) (lo : 22 ≤ t) (hi : t ≤ 30)
      (bd : x.natAbs + y.natAbs + t ≤ 44) :
      cell 782 t x y = v (t-22) x.natAbs y.natAbs := by
    have z := tab (t-22) (by omega) x y (by omega)
    rwa [show 22 + (t-22) = t by omega] at z
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [read]
    unfold v rows
    decide +kernel
  · simp (disch := decide) only [read]
    unfold v rows
    decide +kernel
  · intro x hx hx'
    rw [read 30 _ _ (by decide) (by decide) (by omega)]
    unfold v rows
    have hu : x ≤ 14 := by omega
    interval_cases x <;> decide +kernel
  · simp (disch := decide) only [read]
    unfold v rows
    decide +kernel

/-- Exactly the three boundary sites of the pattern that can fail.
The two outer pairs each see one live interior neighbor, the middle
pair sees two. The five allowed words follow directly from this test. -/
theorem boundary (t : ℕ)
    (h73 : cell 782 t 7 3 = true) (h64 : cell 782 t 6 4 = true)
    (h82 : cell 782 t 8 2 = false) (h55 : cell 782 t 5 5 = false)
    (h83 : cell 782 t 8 3 = false) (h74 : cell 782 t 7 4 = false)
    (h65 : cell 782 t 6 5 = false) :
    ((cell 782 t 9 3 = true ∨ cell 782 t 8 4 = true) ∧
     (cell 782 t 8 4 = false ∨ cell 782 t 7 5 = false) ∧
     (cell 782 t 7 5 = true ∨ cell 782 t 6 6 = true)) ↔
    (cell 782 (t+1) 8 3 = false ∧ cell 782 (t+1) 7 4 = false ∧
     cell 782 (t+1) 6 5 = false) := by
  simp only [cell_succ, Int.reduceAdd, Int.reduceSub, h73, h64, h82, h55, h83, h74, h65]
  cases cell 782 t 9 3 <;> cases cell 782 t 8 4 <;>
    cases cell 782 t 7 5 <;> cases cell 782 t 6 6 <;> decide

-- The edge parameter lets us use the private moving band of R2
-- through its public base and step lemmas.
private theorem persist {Edge : ℕ → Prop}
    (start : Edge 22)
    (advance : ∀ t, 22 ≤ t → Edge t → Edge (t+1))
    (axis : ∀ t, Edge t →
      (∀ x : ℕ, 3 ≤ x → x+17 ≤ t+1 → cell 782 t x 0 = false) →
      cell 782 t 2 0 = false →
      ∀ x : ℕ, 3 ≤ x → x+17 ≤ (t+1)+1 → cell 782 (t+1) x 0 = false)
    (a : H1) (b : H2) (c : H3) (t : ℕ) (ht : 30 ≤ t) :
    cell 782 t 2 1 = true ∧ cell 782 t 3 1 = false ∧
     cell 782 t 4 1 = true ∧ cell 782 t 3 2 = false := by
  let quiet (s : ℕ) : Prop :=
    cell 782 s 2 0 = false ∧ cell 782 s 2 1 = true ∧
    cell 782 s 2 2 = false ∧ cell 782 s 3 1 = false ∧
    cell 782 s 3 2 = false ∧ cell 782 s 3 3 = false ∧
    cell 782 s 4 1 = true ∧ cell 782 s 4 2 = false ∧
    cell 782 s 4 3 = true ∧ cell 782 s 5 1 = false ∧
    cell 782 s 5 2 = true ∧ cell 782 s 5 3 = false ∧
    cell 782 s 5 5 = false ∧ cell 782 s 6 1 = true ∧
    cell 782 s 6 2 = false ∧ cell 782 s 6 3 = false ∧
    cell 782 s 6 4 = true ∧ cell 782 s 6 5 = false ∧
    cell 782 s 7 1 = false ∧ cell 782 s 7 2 = true ∧
    cell 782 s 7 3 = true ∧ cell 782 s 7 4 = false ∧
    cell 782 s 8 1 = true ∧ cell 782 s 8 2 = false ∧
    cell 782 s 8 3 = false
  have orbit : Edge t ∧ (∀ x : ℕ, 3 ≤ x → x+17 ≤ t+1 → cell 782 t x 0 = false) ∧
      quiet t := by
    induction t, ht using Nat.le_induction with
    | base =>
      exact ⟨Nat.le_induction start advance 30 (by decide), initial.2.2⟩
    | succ t ht ih =>
      obtain ⟨edge, dark, q⟩ := ih
      obtain ⟨h20, h21, h22, h31, h32, h33, h41, h42, h43, h51,
          h52, h53, h55, h61, h62, h63, h64, h65, h71, h72, h73, h74, h81, h82, h83⟩ := q
      refine ⟨advance t (by omega) edge, axis t edge dark h20, ?_⟩
      obtain ⟨n83, n74, n65⟩ := (boundary t h73 h64 h82 h55 h83 h74 h65).mp (shell a b c t ht)
      have h30 : cell 782 t 3 0 = false := dark 3 (by decide) (by omega)
      have h40 : cell 782 t 4 0 = false := dark 4 (by decide) (by omega)
      have h50 : cell 782 t 5 0 = false := dark 5 (by decide) (by omega)
      have h60 : cell 782 t 6 0 = false := dark 6 (by decide) (by omega)
      have h70 : cell 782 t 7 0 = false := dark 7 (by decide) (by omega)
      have h80 : cell 782 t 8 0 = false := dark 8 (by decide) (by omega)
      have neg : cell 782 t 2 (-1) = cell 782 t 2 1 := cell_neg_j t 2 1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, n65, ?_, ?_, ?_, n74, ?_, ?_, n83⟩
      all_goals
        simp only [cell_succ, Int.reduceAdd, Int.reduceSub, neg, cell_swap t 2 1,
          cell_swap t 3 2, cell_swap t 4 3, cell_swap t 6 5, cell_swap t 5 4,
          h30, h40, h50, h60, h70, h80, h20, h21, h22, h31, h32, h33, h41,
          h42, h43, h51, h52, h53, h55, h61, h62, h63, h64, h65, h71, h72, h73, h74, h81, h82, h83]
      all_goals
        first
        | rfl
        | cases cell 782 t 1 0 <;> rfl
        | cases cell 782 t 1 1 <;> rfl
        | cases cell 782 t 4 4 <;> rfl
        | cases cell 782 t 5 4 <;> rfl
        | cases cell 782 t 9 1 <;> rfl
        | cases cell 782 t 9 2 <;> rfl
  obtain ⟨_, _, _, h21, _, h31, h32, _, h41, _⟩ := orbit
  exact ⟨h21, h31, h41, h32⟩

private theorem phase (a : H1) (b : H2) (c : H3) (t : ℕ)
    (ht : 22 ≤ t) (hr : t % 4 = 1) :
    cell 782 t 2 1 = true ∧ cell 782 t 3 1 = false ∧
     cell 782 t 4 1 = true ∧ cell 782 t 3 2 = false := by
  by_cases late : 30 ≤ t
  · exact persist inv_base inv_step mid_step a b c t late
  rcases (show t = 25 ∨ t = 29 by omega) with rfl | rfl
  · exact initial.1
  · exact initial.2.1

/-- The same diagonal tests give the three hypotheses of the entire
axis recurrence reduction, including both neighboring steps. -/
theorem allPhases (a : H1) (b : H2) (c : H3) :
    OMA.R_oeis_a284027_R2.H1 ∧ OMA.R_oeis_a284027_R2.H2 ∧ OMA.R_oeis_a284027_R2.H3 := by
  refine ⟨fun t ht hr => (phase a b c t ht hr).1, ?_,
    fun t ht hr => (phase a b c t ht hr).2.2⟩
  intro t ht hr both
  have bad := both.2
  rw [(phase a b c t ht hr).2.1] at bad
  contradiction

theorem main : H1 → H2 → H3 → OMA.R_oeis_a284027_R2_H3_R1.H2 := by
  intro a b c t ht hr
  obtain ⟨_, _, e, f⟩ := phase a b c t ht hr
  obtain ⟨_, _, e', f'⟩ := phase a b c (t+4) (by omega) (by omega)
  exact ⟨e'.trans e.symm, f'.trans f.symm⟩

end OMA.R_oeis_a284027_R2_H3_R1_H2_R1
