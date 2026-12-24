import Mathlib

/-!
# Positional Nash equilibria in multiplayer reachability games

Source: https://arxiv.org/abs/2607.07151
Credit: @winsid96

Alluwaym, Main and Schewe, §§2 and 5. We ask for a pure positional
equilibrium from a specified start. Targets need not be absorbing.
-/

namespace OMA.S_positional_nash_reachability_games

/-- Against fixed opponents, player i can win exactly when some finite
path to a target follows the profile at vertices owned by other players.
A history-dependent strategy can follow any such path. Conversely, a win
has a finite witnessing prefix, even if a deviation uses randomisation. -/
def canReach {n p : ℕ} (edge : Fin n → Fin n → Prop) (owner : Fin n → Fin p)
    (profile : Fin n → Fin n) (start : Fin n) (i : Fin p) (target : Set (Fin n)) : Prop :=
  ∃ v ∈ target, Relation.ReflTransGen
    (fun x y => edge x y ∧ (owner x = i ∨ profile x = y)) start v

/-- A positional profile chooses one legal successor per vertex. Every
player who can win by changing their strategy alone must already win.
Both reachability tests include the starting vertex. -/
theorem main :
    ∀ (n p : ℕ) (edge : Fin n → Fin n → Prop) (owner : Fin n → Fin p)
      (targets : Fin p → Set (Fin n)) (start : Fin n),
      (∀ v, ∃ w, edge v w) →
      ∃ profile : Fin n → Fin n, (∀ v, edge v (profile v)) ∧
        ∀ i, canReach edge owner profile start i (targets i) →
          ∃ t : ℕ, profile^[t] start ∈ targets i := by
  sorry

end OMA.S_positional_nash_reachability_games
