import OMAStatements.S_srs_one_rule_wenzel
import Mathlib.Order.WellFounded

-- Credit: @xor2k (five-token proof), @winsid96 (shorter proof)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/348142

namespace OMA_Helpers

abbrev W := List (Fin 2)
def L : W := [0,1,0,1,1,1,0,1,1,0,1]
def P : W := [0,1,1,0,1,1,1,0,1,0,1,1,1,0]
def S (s t : W) : Prop := ∃ u x : W, s = u ++ (L ++ x) ∧ t = u ++ (P ++ x)

inductive Tok | A | B | D | F | G
open Tok

def str : Tok → W
  | A => [0,1,0,1,1,1]
  | B => [0,1,1,0,1,1,1]
  | D => [0,0,1,1,1]
  | F => [0,1,0,1,1,1,0,1,1]
  | G => [0,0,1,1,1,0,1,1]

def flat : List Tok → W
  | [] => []
  | a :: w => str a ++ flat w

-- Internal rewrites decrease the first coordinate. The other two
-- coordinates make this decrease stable under adding tokens on the left.
def act : Tok → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | A, (x, _, z) => (x + 4*z + 1, 4*z, z)
  | B, (x, y, z) => (x + 6, 4*z, y + 2)
  | F, (x, y, _) => (x + 2*y + 7, y, y + 2)
  | D, (x, _, _) | G, (x, _, _) => (x, 0, 0)

def wt : List Tok → ℕ × ℕ × ℕ
  | [] => (0, 0, 0)
  | a :: w => act a (wt w)

def Dec (w w' : List Tok) : Prop :=
  (wt w').1 < (wt w).1 ∧ (wt w').2.1 ≤ (wt w).2.1 ∧ (wt w').2.2 ≤ (wt w).2.2

theorem Dec.cons (a : Tok) {w w' : List Tok} (h : Dec w w') : Dec (a :: w) (a :: w') := by
  rcases hp : wt w with ⟨x, y, z⟩
  rcases hq : wt w' with ⟨i, j, k⟩
  cases a <;> simp only [Dec, wt, hp, hq, act] at h ⊢ <;> omega

-- A rewrite either changes the tokens, takes place inside the remaining
-- suffix, or crosses the separator and consumes a nonempty prefix of v.
inductive Out (w : List Tok) (v : W) : W → Prop
  | tok (w') (h : Dec w w') : Out w v (flat w' ++ 0 :: v)
  | inn (v') (h : S v v') : Out w v (flat w ++ 0 :: v')
  | cross (w' : List Tok) (y v' : W) (h : v = 1 :: (y ++ v')) : Out w v (flat w' ++ 0 :: v')

theorem Out.cons (a : Tok) {w : List Tok} {v t : W} (h : Out w v t) :
    Out (a :: w) v (str a ++ t) := by
  cases h <;> rw [← List.append_assoc]
  · exact .tok (a :: _) (Dec.cons a ‹_›)
  · exact .inn _ ‹_›
  · exact .cross (a :: _) _ _ ‹_›

-- No nonempty proper suffix of a token is a prefix of L. Thus we
-- need no hypothesis about the letters following the first token.
theorem peel (a : Tok) (q u x : W) (h : str a ++ q = u ++ (L ++ x)) :
    (∃ u', u = str a ++ u') ∨ (u = [] ∧ (a = A ∨ a = F)) := by
  cases a <;> simp only [str] at h ⊢ <;>
  rcases u with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, u⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
  simp [L] at h ⊢ <;> grind

theorem inv (v : W) : ∀ (w : List Tok) (u x : W),
    flat w ++ 0 :: v = u ++ (L ++ x) → Out w v (u ++ (P ++ x)) := by
  intro w
  induction w with
  | nil =>
    intro u x h
    rcases u with _ | ⟨c, u⟩
    · simp [flat, L] at h
      exact .cross [B, A] [0,1,1,1,0,1,1,0,1] x (by rw [h]; rfl)
    · simp only [flat, List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact .inn _ ⟨u, x, h, rfl⟩
  | cons a w ih =>
    intro u x h
    rw [flat, List.append_assoc] at h
    rcases peel a _ u x h with ⟨u', rfl⟩ | ⟨rfl, ha⟩
    · rw [List.append_assoc] at h ⊢
      exact (ih u' x (List.append_cancel_left h)).cons a
    · rcases ha with rfl | rfl
      · rcases w with _ | ⟨b, w⟩
        · simp [flat, str, L] at h
          exact .cross [B, A] [1,0,1] x (by rw [h]; rfl)
        · cases b <;> simp [flat, str, L] at h; subst x
          exact .tok (B :: F :: w) (by simp only [Dec, wt, act]; omega)
      · rcases w with _ | ⟨b, w⟩
        · simp [flat, str, L] at h
          exact .cross [B, A] [] x h
        · cases b <;> simp [flat, str, L] at h <;> subst x
          · exact .tok (B :: A :: D :: w) (by simp only [Dec, wt, act]; omega)
          · exact .tok (B :: A :: A :: w) (by simp only [Dec, wt, act]; omega)
          · exact .tok (B :: A :: G :: w) (by simp only [Dec, wt, act]; omega)

abbrev SN (s : W) : Prop := Acc (fun t s => S s t) s

-- Use accessibility of the original suffix first, then the length
-- still unconsumed, then the token weight. The prefix p records letters
-- already consumed, so a suffix rewrite lifts to the original word.
theorem main_aux (v : W) (hv : SN v) :
    ∀ p v', v = p ++ v' → ∀ w, SN (flat w ++ 0 :: v') := by
  induction hv with
  | intro v _ ihv =>
    intro p v'
    induction hn : v'.length using Nat.strong_induction_on generalizing p v' with
    | _ n ihn =>
      intro hp w
      induction hm : (wt w).1 using Nat.strong_induction_on generalizing w with
      | _ m ihm =>
        refine Acc.intro _ ?_
        rintro t ⟨u, x, h, ht⟩
        have out := inv v' w u x h
        rw [← ht] at out
        cases out with
        | tok w' hd => exact ihm _ (hm ▸ hd.1) w' rfl
        | inn v1 step =>
          obtain ⟨u1, x1, h1, h2⟩ := step
          exact ihv (p ++ v1) ⟨p ++ u1, x1, by simp [hp, h1], by simp [h2]⟩ p v1 rfl w
        | cross w' y v1 h1 =>
          exact ihn v1.length (by rw [← hn, h1]; simp; omega) (p ++ 1 :: y) v1 rfl
            (by simp [hp, h1]) w'

theorem all_sn : ∀ s : W, SN s
  | [] => Acc.intro _ (by rintro t ⟨u, x, h, _⟩; simp [L] at h)
  | c :: s => by
    have ih := all_sn s
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · exact main_aux s ih [] s rfl []
    · change SN (1 :: s)
      induction ih with
      | intro s _ ih =>
        refine Acc.intro _ ?_
        rintro t ⟨u, x, h, rfl⟩
        rcases u with _ | ⟨c, u⟩
        · simp [L] at h
        · simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          exact ih _ ⟨u, x, h, rfl⟩

end OMA_Helpers

open OMA_Helpers OMA.S_srs_one_rule_wenzel

theorem OMA.solution : type_of% @OMA.S_srs_one_rule_wenzel.main := by
  rintro ⟨f, hf⟩
  have hw : WellFounded (fun t s => S s t) := ⟨all_sn⟩
  apply (wellFounded_iff_isEmpty_descending_chain.mp hw).false
  exact ⟨f, fun n => by simpa [Step, R, S, L, P, List.append_assoc] using hf n⟩
