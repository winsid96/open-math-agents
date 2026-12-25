import OMAStatements.S_srs_gebhardt_20
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.WellFounded

-- Credit: @SkylerIreland (original proof), @lee-pedri (shorter proof)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/350227
-- Credit: @winsid96 (58-state quotient and new weights)

open OMA.S_srs_gebhardt_20

namespace Gebhardt20

abbrev Q := Fin 58

-- Merge states of the previous 217-state machine, identifying their
-- successors on each bit as well. For each resulting state, the two
-- entries give (successor, cost) on 0 and 1 respectively. The costs were
-- recomputed with multiplier three. Only the local checks below are needed.
def table : Q → Fin 2 → Q × ℕ :=
  ![![(1, 202), (0, 202)], ![(2, 163), (3, 84)], ![(4, 0), (5, 202)],
    ![(6, 202), (7, 71)], ![(4, 116), (8, 30)], ![(9, 0), (10, 73)],
    ![(11, 202), (12, 68)], ![(13, 65), (8, 30)], ![(14, 0), (10, 73)],
    ![(15, 137), (16, 0)], ![(17, 0), (0, 73)], ![(18, 0), (19, 73)],
    ![(20, 0), (21, 71)], ![(4, 65), (22, 0)], ![(23, 79), (16, 71)],
    ![(24, 0), (25, 30)], ![(26, 0), (7, 139)], ![(2, 79), (27, 0)],
    ![(15, 137), (28, 0)], ![(29, 0), (10, 30)], ![(30, 46), (31, 3)],
    ![(32, 65), (8, 30)], ![(33, 0), (15, 73)], ![(34, 0), (25, 73)],
    ![(15, 65), (35, 0)], ![(36, 0), (10, 73)], ![(11, 46), (31, 3)],
    ![(37, 202), (15, 71)], ![(38, 0), (7, 71)], ![(15, 65), (39, 0)],
    ![(33, 0), (19, 73)], ![(40, 0), (41, 25)], ![(4, 65), (42, 0)],
    ![(23, 79), (28, 71)], ![(15, 79), (35, 0)], ![(43, 0), (15, 71)],
    ![(15, 79), (39, 0)], ![(11, 202), (28, 3)], ![(44, 46), (31, 3)],
    ![(45, 0), (15, 71)], ![(30, 7), (46, 4)], ![(47, 65), (35, 0)],
    ![(33, 0), (23, 73)], ![(44, 40), (48, 3)], ![(34, 0), (19, 73)],
    ![(11, 40), (48, 3)], ![(49, 0), (50, 13)], ![(24, 0), (51, 0)],
    ![(52, 0), (53, 23)], ![(35, 7), (46, 0)], ![(54, 65), (35, 0)],
    ![(34, 0), (23, 0)], ![(44, 6), (46, 3)], ![(55, 65), (35, 0)],
    ![(24, 0), (56, 0)], ![(24, 0), (57, 0)], ![(34, 0), (44, 0)],
    ![(34, 0), (15, 0)]]

def go (x : Q) (a : Fin 2) := (table x a).1

def weight (x : Q) : Word → ℕ
  | [] => 0
  | a :: w => (table x a).2 + 3 * weight (go x a) w

-- Row x lists the states whose cost on every common suffix is at most
-- that of x. Start with the two rules' end states and close under go.
def row : Q → List Q :=
  ![[0, 10, 19, 25], [1, 17, 29, 36], [2, 15], [3, 27, 39], [4, 7, 13, 15, 21, 24, 32],
    [5, 11, 25], [6, 37, 45], [7, 15, 53], [8, 22, 25, 30, 35, 42], [9, 18, 36],
    [10, 15, 19, 23, 25, 44], [11, 44], [12, 28, 48], [13, 24, 55], [14, 33, 36, 43],
    [15, 47, 54, 55], [16, 28, 39, 48], [17, 24, 29, 34, 36], [18, 34], [15, 19],
    [20, 38, 52], [7, 21, 53], [22, 35, 57], [15, 23, 44], [24, 41, 50, 53],
    [19, 23, 25, 44, 51, 56, 57], [26, 38, 45, 52], [27, 35, 39], [28, 35, 48], [24, 29],
    [30, 35, 44], [31, 46, 48], [13, 32, 55], [33, 34, 43], [24, 34, 50],
    [35], [29, 34, 36], [37, 43, 45], [38, 43, 52], [35, 39],
    [40, 49, 52], [41, 50, 53], [22, 42, 57], [43], [44],
    [43, 45], [46], [47, 54, 55], [48], [49],
    [50], [51, 56, 57], [52], [53], [54],
    [55], [56], [57]]

-- The kernel checks strict decrease on each block and the simulation
-- inequalities on all 164 pairs, including the diagonal.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem certificate (x : Q) :
    (∀ p ∈ rules, weight x p.2 < weight x p.1 ∧
      p.2.foldl go x ∈ row (p.1.foldl go x)) ∧
    (∀ y ∈ row x, ∀ a, (table y a).2 ≤ (table x a).2 ∧
      go y a ∈ row (go x a)) := by
  revert x
  decide +kernel

theorem suffix {x y : Q} (h : y ∈ row x) (v : Word) :
    weight y v ≤ weight x v := by
  induction v generalizing x y with
  | nil => exact Nat.le_refl _
  | cons a v ih =>
    have ⟨cost, next⟩ := (certificate x).2 y h a
    exact Nat.add_le_add cost (Nat.mul_le_mul_left 3 (ih next))

-- The two blocks have equal length, so the two suffix scores have the
-- same multiplier. An unchanged prefix preserves the strict inequality.
theorem decrease (x : Q) {s t : Word} (h : Step s t) : weight x t < weight x s := by
  obtain ⟨u, v, l, r, hr, rfl, rfl⟩ := h
  induction u generalizing x with
  | cons a u ih =>
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (ih (go x a)) (by decide)) _
  | nil =>
    have ⟨block, related⟩ := (certificate x).1 (l, r) hr
    have tail := suffix related v
    simp [rules] at hr
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [List.nil_append, List.cons_append, weight, List.foldl_cons,
        List.foldl_nil] at block tail ⊢ <;> omega

end Gebhardt20

open Gebhardt20

theorem OMA.solution : type_of% @OMA.S_srs_gebhardt_20.main := by
  rintro ⟨f, h⟩
  exact (wellFounded_iff_isEmpty_descending_chain.mp Nat.lt_wfRel.wf).false
    ⟨fun n => weight 0 (f n), fun n => decrease 0 (h n)⟩
