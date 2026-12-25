import OMAReductions.R_sync_aperiodic_strong_n_1_R1
import Mathlib.Data.Fintype.Prod

-- Credit: @Qwert-ly (original proof), @winsid96 (path induction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/353671

open OMA.S_sync_aperiodic_strong_n_1 OMA.R_sync_aperiodic_strong_n_1_R1

-- Trahtman's stable order lemma. Aperiodicity alone suffices for this step.
theorem OMA.solution : OMA.R_sync_aperiodic_strong_n_1_R1.H1 := by
  intro n k δ hn _ haper
  classical
  -- Minimize the orbit of a distinct pair. Include diagonal pairs so that
  -- every word preserves the resulting relation without a case split.
  let orbit (a b : Fin n) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun (x, y) => ∃ w, act δ w a = x ∧ act δ w b = y
  obtain ⟨⟨p, q⟩, hp, least⟩ := Finset.exists_min_image
    (Finset.univ.filter fun e : Fin n × Fin n => e.1 ≠ e.2) (fun e => (orbit e.1 e.2).card)
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  let E (x y : Fin n) := (x, y) ∈ orbit p q
  have seed : E p q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, [], rfl, rfl⟩
  have stable (w) : ∀ x y, E x y → E (act δ w x) (act δ w y) := by
    intro x y h
    obtain ⟨u, rfl, rfl⟩ := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u ++ w, act_append .., act_append ..⟩
  -- Any distinct edge can be carried to any edge of E by a single word.
  have move {x y u v} (h : E x y) (hne : x ≠ y) (e : E u v) :
      ∃ w, act δ w x = u ∧ act δ w y = v := by
    have sub : orbit x y ⊆ orbit p q := by
      rintro ⟨a, b⟩ hab
      obtain ⟨w, rfl, rfl⟩ := (Finset.mem_filter.mp hab).2
      exact stable w x y h
    have eq := Finset.eq_of_subset_of_card_le sub
      (least (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    exact (Finset.mem_filter.mp (show (u, v) ∈ orbit x y from eq.symm ▸ e)).2

  -- If a path closes by one edge, the closing edge must be a loop.
  -- Work under any E-preserving map so the induction hypothesis applies
  -- after further letters have been read.
  have close {a c} (path : Relation.ReflTransGen E a c) :
      ∀ f : Fin n → Fin n, (∀ x y, E x y → E (f x) (f y)) → E (f c) (f a) → f c = f a := by
    induction path with
    | refl => exact fun _ _ _ => rfl
    | @tail b c _ edge ih =>
      intro f hf back
      by_contra ne
      obtain ⟨w, left, right⟩ := move back ne (hf _ _ edge)
      let T := act δ w
      -- T sends the closing edge to the last edge of the path. At the
      -- first collapse, the shorter path would have a distinct closing edge.
      have distinct (m : ℕ) : T^[m] (f c) ≠ T^[m] (f a) := by
        induction m with
        | zero => exact ne
        | succ m prev =>
          change T (f c) = f b at left
          change T (f a) = f c at right
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, left, right]
          intro same
          have mono {x y} (h : E x y) := iterate_mono (stable w) m h
          have rev : E (T^[m] (f b)) (T^[m] (f a)) := by rw [same]; exact mono back
          exact prev (same.symm.trans (ih (T^[m] ∘ f) (fun _ _ h => mono (hf _ _ h)) rev))
      obtain ⟨m, hm⟩ := haper w
      exact distinct m (right ▸ iterate_absorb hm (f a))

  refine ⟨Relation.ReflTransGen E, fun _ => .refl, ?_, fun _ _ _ => .trans,
    fun x y a h => h.rec .refl fun _ e ih => ih.tail (stable [a] _ _ e),
    p, q, (Finset.mem_filter.mp hp).2, .single seed⟩
  intro x y h
  induction h with
  | refl => exact fun _ => rfl
  | @tail b c path edge ih =>
    intro rev
    have eq : b = c := close (rev.trans path) id (fun _ _ h => h) edge
    subst c
    exact ih rev
