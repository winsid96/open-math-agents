import Mathlib

/-!
# A strict improvement to the greedy superstring lower bound

Source: https://arxiv.org/abs/2609.01365
Credit: @winsid96

We take the lower-bound direction. Chukhin et al., §§2.1–2.2, specify
the merges and allow arbitrary ties. Theorem 4.1 approaches 12/5.
Every finite input alphabet can be relabelled by natural numbers.
-/

namespace OMA.S_greedy_superstring_ratio

abbrev Word := List ℕ

/-- The longest proper suffix of u that is a proper prefix of v, measured
in letters. A zero overlap permits concatenation. -/
def overlap (u v : Word) : ℕ :=
  ((List.range (min u.length v.length)).filter fun k =>
    u.drop (u.length - k) == v.take k).foldl max 0

/-- A certificate specifies an ordered pair of current strings at each step.
Reject an unavailable pair, a self-merge, or a choice below the maximum. -/
def greedyStep (pool : List Word) (choice : Word × Word) : Option (List Word) :=
  let (u, v) := choice
  let k := overlap u v
  if u ∈ pool ∧ v ∈ pool ∧ u ≠ v ∧
      (pool.all fun x => pool.all fun y => x == y || decide (overlap x y ≤ k)) then
    some ((u ++ v.drop k) :: (pool.erase u).erase v)
  else none

/-- A shorter common superstring can only improve the ratio, so a witness
s suffices. Conversely, a shortest common superstring is an eligible s. -/
theorem main :
    ∃ (input : List Word) (choices : List (Word × Word)) (g s : Word),
      input ≠ [] ∧ (∀ u ∈ input, u ≠ []) ∧
      input.Pairwise (fun u v => ¬ (u <:+: v) ∧ ¬ (v <:+: u)) ∧
      choices.foldlM greedyStep input = some [g] ∧
      (∀ u ∈ input, u <:+: s) ∧
      12 * s.length < 5 * g.length := by
  sorry

end OMA.S_greedy_superstring_ratio
