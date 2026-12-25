import OMAStatements.S_sync_eulerian_half_square
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

-- Credit: @Qwert-ly (counterexample), @winsid96 (shorter proof)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351903

open OMA.S_sync_eulerian_half_square

namespace SevenState

-- Row a lists the successors of states 0 through 6 under letter a.
def machine (p : Fin 7) (a : Fin 5) : Fin 7 :=
  ![![6, 0, 3, 2, 5, 4, 1],
    ![0, 1, 2, 3, 4, 4, 6],
    ![6, 1, 5, 4, 3, 2, 0],
    ![0, 1, 3, 2, 5, 5, 6],
    ![3, 1, 6, 0, 4, 5, 2]] a p

-- First reset to state 4, then follow a path from 4 to q.
def path (q : Fin 7) : List (Fin 5) :=
  [1, 2, 1, 4, 0, 2, 1, 4, 0, 2, 1, 4, 2, 0, 4, 0, 2, 1, 2, 4, 0, 4, 2, 1] ++
    ![[2, 4], [0, 2, 4, 0], [0, 2], [2], [], [0], [0, 2, 4]] q

set_option maxHeartbeats 2000000 in
theorem reaches : ∀ q p : Fin 7, act machine (path q) p = q := by
  decide +kernel

-- Distances from singletons under inverse images. Bit i marks state i.
-- Only the local inequalities and the two endpoints need to be checked.
def distances : List ℕ :=
  [1, 0, 0, 4, 0, 8, 6, 11, 0, 7, 5, 11, 2, 9, 8, 14,
    0, 8, 6, 12, 9, 15, 13, 18, 9, 15, 13, 18, 10, 16, 15, 20,
    0, 7, 7, 12, 8, 15, 13, 18, 8, 15, 13, 18, 10, 16, 15, 20,
    1, 8, 7, 13, 9, 16, 14, 19, 9, 16, 14, 19, 11, 17, 16, 21,
    0, 3, 5, 9, 6, 10, 12, 15, 7, 10, 12, 15, 9, 13, 14, 18,
    8, 11, 12, 16, 14, 17, 19, 21, 14, 17, 19, 21, 16, 19, 20, 23,
    7, 11, 12, 16, 14, 17, 19, 21, 14, 17, 19, 21, 16, 19, 20, 23,
    8, 12, 13, 17, 15, 18, 20, 22, 15, 18, 20, 22, 17, 20, 21, 24]

def score (s : Fin 7 → Bool) : ℕ :=
  distances.getD ((s 0).toNat + 2 * ((s 1).toNat + 2 * ((s 2).toNat + 2 *
    ((s 3).toNat + 2 * ((s 4).toNat + 2 * ((s 5).toNat + 2 * (s 6).toNat)))))) 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
theorem step (a : Fin 5) (s : Fin 7 → Bool) :
    score (fun i => s (machine i a)) ≤ score s + 1 := by
  have test : ∀ (b c d e f g h : Bool) (j : Fin 5),
      let t : Fin 7 → Bool := ![b, c, d, e, f, g, h]
      score (fun i => t (machine i j)) ≤ score t + 1 := by decide +kernel
  have eq : ![s 0, s 1, s 2, s 3, s 4, s 5, s 6] = s := by
    funext i
    fin_cases i <;> rfl
  rw [← eq]
  exact test _ _ _ _ _ _ _ a

-- Prepending a letter pulls the current fibre back one edge.
theorem bound (q : Fin 7) (w : List (Fin 5)) :
    score (fun p => decide (act machine w p = q)) ≤ w.length := by
  induction w with
  | nil =>
    revert q
    decide +kernel
  | cons a w ih =>
    exact (step a (fun p => decide (act machine w p = q))).trans (Nat.succ_le_succ ih)

end SevenState

open SevenState

theorem OMA.disproof : ¬ (type_of% @OMA.S_sync_eulerian_half_square.main) := by
  intro conjecture
  have eu : Eulerian machine :=
    ⟨fun p q => ⟨path q, reaches q p⟩, by decide +kernel⟩
  obtain ⟨w, hw, q, h⟩ :=
    conjecture 7 5 machine (by decide) eu ⟨path 4, 4, reaches 4⟩
  have lower := bound q w
  have full : score (fun _ => true) = 24 := by decide +kernel
  simp only [h, decide_true, full] at lower
  omega
