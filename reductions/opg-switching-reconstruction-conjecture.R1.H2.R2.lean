import OMAReductions.R_opg_switching_reconstruction_conjecture_R1
import Mathlib

/-!
# Switching reconstruction via binomial counts

Credit: @winsid96. Background: R. Stanley, Reconstruction from vertex-switching,
J. Combin. Theory B 38 (1985). The counting argument below takes place inside
a single switching class. It works without any hypotheses on eigenvalues
of the signed adjacency matrix.

Let b(X,Y,S) be one if switching X on S gives a copy of Y, and zero
otherwise. Write a(Y) for the number of automorphisms of Y. For a pair
of nonisomorphic graphs X,Y with matching decks on 2m vertices, define

    f(S) = a(X) b(X,X,S) - a(Y) b(X,Y,S).

Averaging f over the neighbors of any cube vertex gives zero. Indeed the
automorphism factors count all isomorphisms, so each permutation can carry
a toggled coordinate to its own image before applying the deck bijection.
Summing over a layer gives a recurrence. The sum on sets of size 2r is
(-1)^r choose(m,r) a(X). On summing over even r, at least
2^(m-1) subsets of size divisible by four must switch X into a copy of
itself. Complementary subsets count separately. The argument applies in both directions.

The two remaining questions use counts of subsets and permutations only.
H1 asks whether the weighted identities force equal automorphism counts.
H2 excludes the resulting unweighted identities. Each test includes the
individual neighbor equations at the singletons as well as all even layers.
-/

namespace OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R2

open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The cube adjacency operator is symmetric. Use it to move a zero
neighbor sum onto any test function without choosing an ordering of V. -/
theorem cube_test (f : Finset V → ℤ)
    (hz : ∀ S, ∑ v : V, f (if v ∈ S then S.erase v else insert v S) = 0)
    (g : Finset V → ℤ) :
    ∑ S : Finset V, (∑ v : V, g (if v ∈ S then S.erase v else insert v S)) * f S = 0 := by
  let t (v : V) (S : Finset V) := if v ∈ S then S.erase v else insert v S
  have ht (v : V) : Function.Involutive (t v) := by
    intro S
    by_cases h : v ∈ S
    · simp [t,h,insert_erase h]
    · simp [t,h]
  calc
    _ = ∑ v : V, ∑ S : Finset V, g (t v S) * f S := by
      simp only [sum_mul]
      exact sum_comm
    _ = ∑ v : V, ∑ S : Finset V, g S * f (t v S) := by
      refine sum_congr rfl fun v _ => ?_
      apply Fintype.sum_equiv (ht v).toPerm
      intro S
      change g (t v S) * f S = g (t v S) * f (t v (t v S))
      rw [ht v S]
    _ = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro S _
      rw [← mul_sum]
      exact mul_eq_zero_of_right _ (hz S)

/-- A radius k+1 layer sees each set of size k from its complement,
and each set of size k+2 from its members. -/
theorem cube_neighbors (S : Finset V) (k : ℕ) :
    (∑ v : V, if (if v ∈ S then S.erase v else insert v S).card = k+1
      then (1:ℤ) else 0) =
    (if S.card = k+2 then ((k:ℤ)+2) else 0) +
    (if S.card = k then ((Fintype.card V:ℤ)-k) else 0) := by
  have h1 : (∑ v : V, if v ∈ S then (1:ℤ) else 0) = S.card := by
    rw [sum_boole]
    simp
  have h2 : (∑ v : V, if v ∉ S then (1:ℤ) else 0) =
      (Fintype.card V:ℤ)-S.card := by
    rw [sum_boole]
    have he : (univ.filter fun v => v ∉ S) = Sᶜ := by ext; simp
    rw [he,card_compl,Nat.cast_sub S.card_le_univ]
  calc
    _ = (∑ v : V, if S.card = k+2 then (if v ∈ S then (1:ℤ) else 0) else 0) +
        ∑ v : V, if S.card = k then (if v ∉ S then (1:ℤ) else 0) else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : v ∈ S
      · have hs := card_erase_of_mem hv
        have hp : 0 < S.card := card_pos.mpr ⟨v,hv⟩
        simp only [if_pos hv]
        split_ifs <;> omega
      · simp [hv,card_insert_of_notMem hv]
    _ = _ := by
      rw [sum_ite_irrel,sum_ite_irrel,h1,h2]
      simp only [sum_const_zero]
      split_ifs <;> omega

theorem shell_recurrence (f : Finset V → ℤ)
    (hz : ∀ S, ∑ v : V, f (if v ∈ S then S.erase v else insert v S) = 0) (k : ℕ) :
    ((k:ℤ)+2) * (∑ S : Finset V, if S.card = k+2 then f S else 0) +
    ((Fintype.card V:ℤ)-k) * (∑ S : Finset V, if S.card = k then f S else 0) = 0 := by
  have he := cube_test f hz (fun T => if T.card = k+1 then 1 else 0)
  simp only [cube_neighbors] at he
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine Eq.trans (sum_congr rfl fun S _ => ?_) he
  split_ifs <;> ring

theorem even_shells {m : ℕ} (hn : Fintype.card V = 2*m) (f : Finset V → ℤ)
    (hz : ∀ S, ∑ v : V, f (if v ∈ S then S.erase v else insert v S) = 0) :
    ∀ r ≤ m, (∑ S : Finset V, if S.card = 2*r then f S else 0) =
      (-1:ℤ)^r * m.choose r * f ∅ := by
  intro r hr
  induction r with
  | zero => simp
  | succ r ih =>
    have h := shell_recurrence f hz (2*r)
    rw [hn,ih (by omega)] at h
    have hb := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_succ_right_eq m r)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : r ≤ m)] at hb
    push_cast at h
    rw [Nat.mul_succ,pow_succ]
    apply mul_left_cancel₀ (show (2:ℤ)*r+2 ≠ 0 by omega)
    linear_combination h + 2 * (-1:ℤ)^r * f ∅ * hb

/-- Split the binomial identities by subset size modulo four. -/
theorem split_weights {m : ℕ} (hm : 0 < m) (t : ℕ) (ht : t < 2) :
    ∑ r ∈ range (m+1), (if r % 2 = t then (m.choose r:ℤ) else 0) = (2:ℤ)^(m-1) := by
  have hp : (∑ r ∈ range (m+1), (m.choose r:ℤ)) = (2:ℤ)^m := by
    exact_mod_cast Nat.sum_range_choose m
  have hz := Int.alternating_sum_range_choose_of_ne hm.ne'
  have hs (r : ℕ) : (-1:ℤ)^r = (-1:ℤ)^(r%2) := by
    calc
      _ = (-1:ℤ)^(r%2+2*(r/2)) := congrArg _ (Nat.mod_add_div r 2).symm
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  have he : 2*(∑ r ∈ range (m+1), (if r%2 = t then (m.choose r:ℤ) else 0)) =
      (∑ r ∈ range (m+1), (m.choose r:ℤ)) +
      (-1:ℤ)^t * ∑ r ∈ range (m+1), (-1:ℤ)^r * (m.choose r:ℤ) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [hs r]
    rcases (show t = 0 ∨ t = 1 by omega) with e|e <;>
      rcases (show r%2 = 0 ∨ r%2 = 1 by omega) with z|z <;>
      norm_num [e,z] <;> ring
  rw [hp,hz,mul_zero,add_zero] at he
  rw [show (2:ℤ)^m = 2^(m-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hm]] at he
  linarith

omit [DecidableEq V] in
theorem mod_four {m : ℕ} (hm : 0 < m) (hn : Fintype.card V = 2*m)
    (f : Finset V → ℤ) (a : ℤ)
    (hs : ∀ r ≤ m, (∑ S : Finset V, if S.card = 2*r then f S else 0) =
      (-1:ℤ)^r * m.choose r * a) (t : ℕ) (ht : t < 2) :
    (∑ S : Finset V, if S.card % 4 = 2*t then f S else 0) =
      (-1:ℤ)^t * 2^(m-1) * a := by
  calc
    _ = ∑ S : Finset V, ∑ r ∈ range (m+1), if r%2 = t then
        (if S.card = 2*r then f S else 0) else 0 := by
      refine sum_congr rfl fun S _ => ?_
      have hp := S.card_le_univ
      by_cases e : S.card % 4 = 2*t
      · rw [if_pos e,sum_eq_single_of_mem (S.card/2) (mem_range.mpr (by omega))]
        · rw [if_pos (by omega : S.card / 2 % 2 = t),if_pos (by omega : S.card = 2*(S.card/2))]
        · intro r _ h
          rw [if_neg (show S.card ≠ 2*r by omega)]
          simp
      · rw [if_neg e]
        symm
        apply sum_eq_zero
        intro r _
        split_ifs <;> first | rfl | omega
    _ = (-1:ℤ)^t * (∑ r ∈ range (m+1), if r%2 = t then (m.choose r:ℤ) else 0) * a := by
      rw [sum_comm,mul_sum,sum_mul]
      refine sum_congr rfl fun r hr => ?_
      rw [sum_ite_irrel,hs r (by simpa using hr)]
      split
      · rename_i h
        have eq : (-1:ℤ)^r = (-1:ℤ)^t := by
          conv => lhs; rw [← Nat.mod_add_div r 2,pow_add,pow_mul,h]
          norm_num
        rw [eq]
      · simp
    _ = _ := by rw [split_weights hm t ht]

omit [DecidableEq V] in
theorem self_at_four {m : ℕ} (hm : 0 < m) (hn : Fintype.card V = 2*m)
    (X Y : Finset V → ℤ) {a b : ℤ} (ha : 0 < a) (hb : 0 ≤ b)
    (hy : ∀ S, 0 ≤ Y S)
    (hs : ∀ r ≤ m, (∑ S : Finset V, if S.card = 2*r then a*X S - b*Y S else 0) =
      (-1:ℤ)^r * m.choose r * a) :
    (2:ℤ)^(m-1) ≤ ∑ S : Finset V, if S.card % 4 = 0 then X S else 0 := by
  have e := mod_four hm hn (fun S => a*X S - b*Y S) a hs 0 (by decide)
  simp only [Nat.mul_zero,pow_zero,one_mul] at e
  apply le_of_mul_le_mul_left _ ha
  rw [mul_comm a,← e,mul_sum]
  refine sum_le_sum fun S _ => ?_
  split
  · exact sub_le_self _ (mul_nonneg hb (hy S))
  · simp

open OMA.S_opg_switching_reconstruction_conjecture

omit [Fintype V] in
/-- Switching on the target of a permutation toggles the corresponding
preimage label on the source. This also covers the diagonal. -/
theorem toggle_match (A B : SimpleGraph V) [DecidableRel B.Adj] (S : Finset V)
    (π : Equiv.Perm V) (v x y : V) :
    let T := if v ∈ S then S.erase v else insert v S
    (B.Adj (π x) (π y) ↔ ((A.Adj x y ↔ x ∈ T) ↔ y ∈ T)) ↔
    ((switch B (π v)).Adj (π x) (π y) ↔ ((A.Adj x y ↔ x ∈ S) ↔ y ∈ S)) := by
  intro T
  by_cases e : x = y
  · subst y
    simp
  have h : (switch B (π v)).Adj (π x) (π y) ↔
      if x = v ∨ y = v then ¬B.Adj (π x) (π y) else B.Adj (π x) (π y) := by
    unfold switch
    rw [SimpleGraph.fromRel_adj]
    have hh := B.adj_comm (π x) (π y)
    simp only [π.injective.eq_iff,ne_eq]
    grind
  rw [h]
  dsimp only [T]
  by_cases hv : v ∈ S <;> simp only [hv,↓reduceIte,mem_erase,mem_insert] <;> grind

theorem count_cards (c : SimpleGraph V → SimpleGraph V → Finset V → ℤ)
    (hc : ∀ A B S, c A B S = ∑ π : Equiv.Perm V,
      if ∀ x y, B.Adj (π x) (π y) ↔ ((A.Adj x y ↔ x ∈ S) ↔ y ∈ S) then (1:ℤ) else 0)
    (A B : SimpleGraph V) [DecidableRel B.Adj] (S : Finset V) :
    (∑ v, c A B (if v ∈ S then S.erase v else insert v S)) =
    ∑ v, c A (switch B v) S := by
  simp only [hc]
  rw [sum_comm]
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun π _ => Fintype.sum_equiv π _ _ fun v => ?_
  simp only [toggle_match]

theorem count_transport (c : SimpleGraph V → SimpleGraph V → Finset V → ℤ)
    (hc : ∀ A B S, c A B S = ∑ π : Equiv.Perm V,
      if ∀ x y, B.Adj (π x) (π y) ↔ ((A.Adj x y ↔ x ∈ S) ↔ y ∈ S) then (1:ℤ) else 0)
    (A : SimpleGraph V) (S : Finset V) {B D : SimpleGraph V} (e : B ≃g D) :
    c A B S = c A D S := by
  rw [hc,hc]
  refine Fintype.sum_equiv (Equiv.mulLeft (e.toEquiv : Equiv.Perm V)) _ _ fun π => ?_
  change _ = if ∀ x y, D.Adj (e (π x)) (e (π y)) ↔
    ((A.Adj x y ↔ x ∈ S) ↔ y ∈ S) then (1:ℤ) else 0
  simp only [e.map_adj_iff]

theorem deck_kernel (c : SimpleGraph V → SimpleGraph V → Finset V → ℤ)
    (hc : ∀ A B S, c A B S = ∑ π : Equiv.Perm V,
      if ∀ x y, B.Adj (π x) (π y) ↔ ((A.Adj x y ↔ x ∈ S) ↔ y ∈ S) then (1:ℤ) else 0)
    (A G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (σ : Equiv.Perm V) (hd : ∀ v, Nonempty (switch G v ≃g switch H (σ v))) (S : Finset V) :
    let f := fun T => c A G T - c A H T
    ∑ v : V, f (if v ∈ S then S.erase v else insert v S) = 0 := by
  dsimp only
  rw [sum_sub_distrib,count_cards c hc,count_cards c hc,sub_eq_zero]
  exact Fintype.sum_equiv σ _ _ fun v => count_transport c hc A S (hd v).some

/-- The number of realizations of a successful switch is exactly the
automorphism count of its destination. -/
theorem fiber_count (c : SimpleGraph V → SimpleGraph V → Finset V → ℤ)
    (hc : ∀ A B S, c A B S = ∑ π : Equiv.Perm V,
      if ∀ x y, B.Adj (π x) (π y) ↔ ((A.Adj x y ↔ x ∈ S) ↔ y ∈ S) then (1:ℤ) else 0)
    (b : SimpleGraph V → SimpleGraph V → Finset V → ℤ)
    (hb : ∀ A B S, b A B S = if ∃ π : Equiv.Perm V, ∀ x y,
      B.Adj (π x) (π y) ↔ ((A.Adj x y ↔ x ∈ S) ↔ y ∈ S) then (1:ℤ) else 0)
    (A B : SimpleGraph V) (S : Finset V) :
    c A B S = c B B ∅ * b A B S := by
  rw [hb]
  split
  · rename_i h
    obtain ⟨π,hπ⟩ := h
    rw [mul_one,hc,hc]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun ρ => ?_
    have he : (∀ x y, B.Adj (ρ x) (ρ y) ↔ B.Adj x y) ↔
        (∀ x y, B.Adj (ρ (π x)) (ρ (π y)) ↔ ((A.Adj x y ↔ x ∈ S) ↔ y ∈ S)) := by
      constructor
      · intro h x y
        exact (h _ _).trans (hπ _ _)
      · intro h x y
        obtain ⟨x,rfl⟩ := π.surjective x
        obtain ⟨y,rfl⟩ := π.surjective y
        exact (h x y).trans (hπ x y).symm
    change _ = if ∀ x y, B.Adj (ρ (π x)) (ρ (π y)) ↔
      ((A.Adj x y ↔ x ∈ S) ↔ y ∈ S) then (1:ℤ) else 0
    simp only [notMem_empty,iff_false,not_not,he]
  · rename_i h
    rw [mul_zero,hc]
    exact sum_eq_zero fun π _ => if_neg (fun he => h ⟨π,he⟩)

theorem aut_positive (c : SimpleGraph V → SimpleGraph V → Finset V → ℤ)
    (hc : ∀ A B S, c A B S = ∑ π : Equiv.Perm V,
      if ∀ x y, B.Adj (π x) (π y) ↔ ((A.Adj x y ↔ x ∈ S) ↔ y ∈ S) then (1:ℤ) else 0) (A : SimpleGraph V) :
    0 < c A A ∅ := by
  rw [hc,sum_boole]
  have hp : 0 < (univ.filter fun π : Equiv.Perm V => ∀ x y,
      A.Adj (π x) (π y) ↔ ((A.Adj x y ↔ x ∈ (∅ : Finset V)) ↔ y ∈ (∅ : Finset V))).card :=
    card_pos.mpr ⟨Equiv.refl V,by simp⟩
  exact_mod_cast hp

theorem count_zero (c : SimpleGraph V → SimpleGraph V → Finset V → ℤ)
    (hc : ∀ A B S, c A B S = ∑ π : Equiv.Perm V,
      if ∀ x y, B.Adj (π x) (π y) ↔ ((A.Adj x y ↔ x ∈ S) ↔ y ∈ S) then (1:ℤ) else 0) {A B : SimpleGraph V}
    (hne : ¬Nonempty (A ≃g B)) : c A B ∅ = 0 := by
  rw [hc]
  refine sum_eq_zero fun π _ => if_neg fun he => hne ?_
  refine ⟨{ toEquiv := π, map_rel_iff' := ?_ }⟩
  intro x y
  change B.Adj (π x) (π y) ↔ A.Adj x y
  simpa using he x y

theorem one_way (c : SimpleGraph V → SimpleGraph V → Finset V → ℤ)
    (hc : ∀ A B S, c A B S = ∑ π : Equiv.Perm V,
      if ∀ x y, B.Adj (π x) (π y) ↔ ((A.Adj x y ↔ x ∈ S) ↔ y ∈ S) then (1:ℤ) else 0)
    (b : SimpleGraph V → SimpleGraph V → Finset V → ℤ)
    (hb : ∀ A B S, b A B S = if ∃ π : Equiv.Perm V, ∀ x y,
      B.Adj (π x) (π y) ↔ ((A.Adj x y ↔ x ∈ S) ↔ y ∈ S) then (1:ℤ) else 0) {m : ℕ}
    (hm : 0 < m) (hn : Fintype.card V = 2*m)
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (σ : Equiv.Perm V)
    (hd : ∀ v, Nonempty (switch G v ≃g
      switch H (σ v)))
    (hne : ¬Nonempty (G ≃g H)) :
    (2:ℤ)^(m-1) ≤ (∑ S : Finset V, if S.card % 4 = 0 then b G G S else 0) ∧
    (∀ r ≤ m, (∑ S : Finset V, if S.card = 2*r then
        c G G ∅ * b G G S - c H H ∅ * b G H S else 0) =
      (-1:ℤ)^r * m.choose r * c G G ∅) ∧
    (∀ i : V, (∑ v : V, let S : Finset V := if v = i then ∅ else {v,i}
        c G G ∅ * b G G S - c H H ∅ * b G H S) = 0) := by
  let f := fun S => c G G S - c G H S
  have hz : ∀ S : Finset V, ∑ v : V, f (if v ∈ S then S.erase v else insert v S) = 0 :=
    deck_kernel c hc G G H σ hd
  have hf : f ∅ = c G G ∅ := by simp [f,count_zero c hc hne]
  have he (S) : f S = c G G ∅ * b G G S - c H H ∅ * b G H S :=
    congrArg₂ (· - ·) (fiber_count c hc b hb G G S) (fiber_count c hc b hb G H S)
  have hb0 (A B S) : 0 ≤ b A B S := by rw [hb]; split <;> decide
  have e : ∀ r ≤ m, (∑ S : Finset V, if S.card = 2*r then
        c G G ∅ * b G G S - c H H ∅ * b G H S else 0) =
      (-1:ℤ)^r * m.choose r * c G G ∅ := by
    intro r hr
    have h := even_shells hn f hz r hr
    rw [hf] at h
    simpa only [he] using h
  refine ⟨self_at_four hm hn (b G G) (b G H) (aut_positive c hc G)
    (aut_positive c hc H).le (hb0 G H) e,e,?_⟩
  intro i
  have ht := hz {i}
  refine Eq.trans (sum_congr rfl fun v _ => ?_) ht
  by_cases hv : v = i
  · subst v
    simp [he]
  · simp [hv,he]

/-- Do the two weighted distance distributions and the pair counts
force equality of ordinary automorphism counts? -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ)
    (G H : SimpleGraph V), 8 ≤ m → m % 2 = 0 → Fintype.card V = 2*m →
  let b := fun (A B : SimpleGraph V) (S : Finset V) =>
    if ∃ π : Equiv.Perm V, ∀ x y, B.Adj (π x) (π y) ↔
      ((A.Adj x y ↔ x ∈ S) ↔ y ∈ S) then (1:ℤ) else 0
  let a := fun A : SimpleGraph V => ∑ π : Equiv.Perm V,
    if ∀ x y, A.Adj (π x) (π y) ↔ A.Adj x y then (1:ℤ) else 0
  let test := fun X Y : SimpleGraph V =>
    let f := fun S => a X * b X X S - a Y * b X Y S
    (2:ℤ)^(m-1) ≤ (∑ S : Finset V, if S.card % 4 = 0 then b X X S else 0) ∧
    (∀ r ≤ m, (∑ S : Finset V, if S.card = 2*r then f S else 0) =
      (-1:ℤ)^r * m.choose r * a X) ∧
    (∀ i : V, (∑ v : V, f (if v = i then ∅ else {v,i})) = 0)
  test G H → test H G → a G = a H

/-- Can the unweighted binomial difference hold in both directions
for two orbits with exponentially many self-switches? -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ)
    (G H : SimpleGraph V), 8 ≤ m → m % 2 = 0 → Fintype.card V = 2*m →
  let b := fun (A B : SimpleGraph V) (S : Finset V) =>
    if ∃ π : Equiv.Perm V, ∀ x y, B.Adj (π x) (π y) ↔
      ((A.Adj x y ↔ x ∈ S) ↔ y ∈ S) then (1:ℤ) else 0
  let test := fun X Y : SimpleGraph V =>
    let f := fun S => b X X S - b X Y S
    (2:ℤ)^(m-1) ≤ (∑ S : Finset V, if S.card % 4 = 0 then b X X S else 0) ∧
    (∀ r ≤ m, (∑ S : Finset V, if S.card = 2*r then f S else 0) =
      (-1:ℤ)^r * m.choose r) ∧
    (∀ i : V, (∑ v : V, f (if v = i then ∅ else {v,i})) = 0)
  test G H → test H G → False

theorem unweight (b : SimpleGraph V → SimpleGraph V → Finset V → ℤ)
    (a : SimpleGraph V → ℤ) (m : ℕ) (G H : SimpleGraph V)
    (hp : 0 < a G) (he : a G = a H)
    (hw : (2:ℤ)^(m-1) ≤ (∑ S : Finset V, if S.card % 4 = 0 then b G G S else 0) ∧
      (∀ r ≤ m, (∑ S : Finset V, if S.card = 2*r then
        a G * b G G S - a H * b G H S else 0) =
        (-1:ℤ)^r * m.choose r * a G) ∧
      (∀ i : V, (∑ v : V, let S : Finset V := if v = i then ∅ else {v,i}
        a G * b G G S - a H * b G H S) = 0)) :
    (2:ℤ)^(m-1) ≤ (∑ S : Finset V, if S.card % 4 = 0 then b G G S else 0) ∧
      (∀ r ≤ m, (∑ S : Finset V, if S.card = 2*r then
        b G G S - b G H S else 0) = (-1:ℤ)^r * m.choose r) ∧
      (∀ i : V, (∑ v : V, let S : Finset V := if v = i then ∅ else {v,i}
        b G G S - b G H S) = 0) := by
  refine ⟨hw.1,?_,?_⟩
  · intro r hr
    apply mul_left_cancel₀ hp.ne'
    rw [mul_sum,mul_comm (a G) ((-1:ℤ)^r * _)]
    have hu := hw.2.1 r hr
    rw [← he] at hu
    simpa only [mul_ite,mul_zero,mul_sub] using hu
  · intro i
    apply mul_left_cancel₀ hp.ne'
    rw [mul_sum,mul_zero]
    have hu := hw.2.2 i
    rw [← he] at hu
    simpa only [mul_sub] using hu

theorem main : H1 → H2 → OMA.R_opg_switching_reconstruction_conjecture_R1.H2 := by
  intro h₁ h₂ V _ _ G H _ _ hn hd hdeck
  obtain ⟨σ,hσ⟩ := hdeck
  let m := Fintype.card V / 2
  have hm : 8 ≤ m := by unfold m; omega
  have he : m % 2 = 0 := by unfold m; omega
  have hv : Fintype.card V = 2*m := by unfold m; omega
  let c := fun (A B : SimpleGraph V) (S : Finset V) =>
    ∑ π : Equiv.Perm V, if ∀ x y, B.Adj (π x) (π y) ↔
      ((A.Adj x y ↔ x ∈ S) ↔ y ∈ S) then (1:ℤ) else 0
  let b := fun (A B : SimpleGraph V) (S : Finset V) =>
    if ∃ π : Equiv.Perm V, ∀ x y, B.Adj (π x) (π y) ↔
      ((A.Adj x y ↔ x ∈ S) ↔ y ∈ S) then (1:ℤ) else 0
  let a := fun A : SimpleGraph V => ∑ π : Equiv.Perm V,
    if ∀ x y, A.Adj (π x) (π y) ↔ A.Adj x y then (1:ℤ) else 0
  have ha (A) : c A A ∅ = a A := by simp [c,a]
  have hp (A) : 0 < a A := by
    rw [← ha]
    exact aut_positive c (by intros; rfl) A
  by_contra bad
  have bad' : ¬Nonempty (H ≃g G) := fun ⟨e⟩ => bad ⟨e.symm⟩
  have hτ : ∀ v, Nonempty (switch H v ≃g switch G (σ.symm v)) := by
    intro v
    have ht := hσ (σ.symm v)
    rw [σ.apply_symm_apply] at ht
    exact ⟨ht.some.symm⟩
  have p := one_way c (by intros; rfl) b (by intros; rfl) (by omega) hv G H σ hσ bad
  have q := one_way c (by intros; rfl) b (by intros; rfl) (by omega) hv H G σ.symm hτ bad'
  simp only [ha] at p q
  have e : a G = a H := h₁ V m G H hm he hv p q
  exact h₂ V m G H hm he hv (unweight b a m G H (hp G) e p) (unweight b a m H G (hp H) e.symm q)

end OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R2
