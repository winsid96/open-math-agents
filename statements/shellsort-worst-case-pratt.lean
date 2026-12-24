import Mathlib

/-!
# Can decreasing Shellsort gaps beat Pratt's worst-case order?

Source: https://math.mit.edu/~poonen/papers/shell.pdf
Credit: @winsid96

We use straight insertion and count key comparisons as in Okechukwu,
https://hexagonmath.org/2612.06420v1, §1.1. The question here requires
strictly decreasing gaps, including a final pass at gap one.
-/

namespace OMA.S_shellsort_worst_case_pratt

/-- Insert the key at i in its gap chain. A swap moves it left by h, so
starting with i units of fuel suffices. A failed comparison also costs one. -/
def insertKey (h : ℕ) : ℕ → ℕ → List ℕ → List ℕ × ℕ
  | 0, _, a => (a, 0)
  | fuel + 1, i, a =>
    if h = 0 ∨ i < h then (a, 0)
    else
      let x := a.getD i 0
      let y := a.getD (i - h) 0
      if x < y then
        let (b, cost) := insertKey h fuel (i - h) ((a.set i y).set (i - h) x)
        (b, cost + 1)
      else (a, 1)

/-- Increasing position order interleaves the disjoint residue classes modulo h. -/
def gapPass (h : ℕ) (a : List ℕ) : List ℕ × ℕ :=
  (List.range a.length).foldl (fun acc i =>
    let (b, cost) := insertKey h i i acc.1
    (b, acc.2 + cost)) (a, 0)

def shellsort (gaps a : List ℕ) : List ℕ × ℕ :=
  gaps.foldl (fun acc h =>
    let (b, cost) := gapPass h acc.1
    (b, acc.2 + cost)) (a, 0)

/-- The schedule depends only on the input size. Requiring the bound for
every positive multiplier K expresses little-o uniformly over permutations. -/
theorem main :
    ∃ gaps : ℕ → List ℕ,
      (∀ n, (gaps n).Pairwise (· > ·) ∧ (gaps n).getLast? = some 1) ∧
      ∀ K : ℕ, 0 < K → ∃ N : ℕ, ∀ n ≥ N, ∀ a : List ℕ, a.Perm (List.range n) →
        K * (shellsort (gaps n) a).2 ≤ n * (Nat.log2 n) ^ 2 := by
  sorry

end OMA.S_shellsort_worst_case_pratt
