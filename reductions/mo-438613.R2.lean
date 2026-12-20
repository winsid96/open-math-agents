import OMAStatements.S_mo_438613
import Mathlib.Logic.Small.Set
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Nat.Basic

-- Reduction mo-438613.R2 of Is the hypotenuse operation associative in every Tarski plane?
-- Credit: @winsid96

/-!
Hjelmslev, Beiträge zur nicht-Eudoxischen Geometrie I–II, §3 (2°), p. 5.
Use a skew chain with successive lengths a, b, c. Only the last two edges
start in the plane. The first edge is built by extending a single normal.

Both hypotheses use a length map d, so congruence is equality in L.
No order, addition or real-valued metric on L is assumed.
-/

namespace OMA.R_mo_438613_R2

open OMA.S_mo_438613

/-- Spatial extension at a given point. The plane lies on the bisector of
a pair U,V with the given midpoint. No normal of prescribed length is required. -/
def H1 : Prop :=
  ∀ (P : Type) (g : TarskiPlane P) (o : P),
  ∃ (X L : Type) (B : X → X → X → Prop) (d : X → X → L) (i : P → X) (U V : X),
    (∀ a b, d a b = d b a) ∧
    (∀ a b c, d a b = d c c → a = b) ∧
    (∀ a b c d₀, ∃ x, B a b x ∧ d b x = d c d₀) ∧
    (∀ a a' b b' c c' e e', d a b = d a' b' → d b c = d b' c' →
      d a e = d a' e' → d b e = d b' e' → B a b c → B a' b' c' → a ≠ b →
      d c e = d c' e') ∧
    (∀ a b, B a b a → a = b) ∧
    (∀ a b c p q, B a p c → B b q c → ∃ x, B p x b ∧ B q x a) ∧
    (∀ x y z, g.bet x y z → B (i x) (i y) (i z)) ∧
    (∀ x y z w, g.congruent x y z w ↔ d (i x) (i y) = d (i z) (i w)) ∧
    U ≠ i o ∧ B U (i o) V ∧ ∀ x, d (i x) U = d (i x) V

/-- Right-triangle congruence in neutral geometry, without a dimension bound.
The two reflected points are explicit. This includes zero legs. -/
def H2 : Prop :=
  ∀ (X L : Type) (B : X → X → X → Prop) (d : X → X → L),
  ((∀ a b, d a b = d b a) ∧
    (∀ a b c, d a b = d c c → a = b) ∧
    (∀ a b c d₀, ∃ x, B a b x ∧ d b x = d c d₀) ∧
    (∀ a a' b b' c c' e e', d a b = d a' b' → d b c = d b' c' →
      d a e = d a' e' → d b e = d b' e' → B a b c → B a' b' c' → a ≠ b →
      d c e = d c' e') ∧
    (∀ a b, B a b a → a = b) ∧
    (∀ a b c p q, B a p c → B b q c → ∃ x, B p x b ∧ B q x a)) →
  ∀ a b c c' x y z z',
    B c b c' → d c b = d b c' → d a c = d a c' →
    B z y z' → d z y = d y z' → d x z = d x z' →
    d a b = d x y → d b c = d y z → d a c = d x z

/-- Work with the actual vertices of the four triangles. The common
diagonal joins the new vertex A to the far end r of the chain A,p,q,r. -/
lemma skewChain (extend : H1) (sas : H2) {P : Type} (g : TarskiPlane P)
    (x y z u v w p q r s t l : P)
    (ab : RightAngle g x y z) (left : RightAngle g u v w)
    (bc : RightAngle g p q r) (right : RightAngle g s t l)
    (ha : g.congruent x y s t) (hb : g.congruent y z p q)
    (hc : g.congruent v w q r) (hab : g.congruent x z u v)
    (hbc : g.congruent p r t l) : g.congruent u w s l := by
  obtain ⟨X, L, B, d, i, U, V, sym, ident, seg, five, bid, pasch, bet, cong,
    ne, axis, bisect⟩ := extend P g p
  have compare := sas X L B d ⟨sym, ident, seg, five, bid, pasch⟩
  have mid : d U (i p) = d (i p) V := (sym _ _).trans (bisect p)
  obtain ⟨A, line, lengthA⟩ := seg U (i p) (i x) (i y)
  -- The initial normal sees equal radii equally by right-triangle
  -- congruence. Five segments transports this to A, even when A = i p.
  have radial : ∀ j k, g.congruent p j p k → d A (i j) = d A (i k) := by
    intro j k h
    have h₀ := (cong _ _ _ _).mp h
    have h₁ : d (i j) (i p) = d (i k) (i p) :=
      (sym _ _).trans (h₀.trans (sym _ _))
    have h₂ := compare _ _ _ _ _ _ _ _ axis mid (bisect j) axis mid (bisect k) h₁ rfl
    exact five U U (i p) (i p) A A (i j) (i k) rfl rfl
      ((sym _ _).trans (h₂.trans (sym _ _))) h₀ line line ne
  have normal : ∀ j, ∃ j', B (i j) (i p) (i j') ∧
      d (i j) (i p) = d (i p) (i j') ∧ d A (i j) = d A (i j') := by
    intro j
    obtain ⟨j', hj, he⟩ := g.segmentConstruction j p j p
    have e := (cong _ _ _ _).mp he
    exact ⟨j', bet _ _ _ hj, e.symm, radial _ _ ((cong _ _ _ _).mpr
      ((sym _ _).trans e.symm))⟩
  obtain ⟨q', bq, mq, eq⟩ := normal q
  obtain ⟨r', br, mr, er⟩ := normal r
  obtain ⟨z', bz, mz, ez⟩ := ab
  obtain ⟨w', bw, mw, ew⟩ := left
  obtain ⟨r₂, b₂, m₂, e₂⟩ := bc
  obtain ⟨l', bl, ml, el⟩ := right
  have leg : d A (i p) = d (i x) (i y) := (sym _ _).trans lengthA
  have aq : d A (i q) = d (i x) (i z) :=
    compare _ _ _ _ _ _ _ _ bq mq eq (bet _ _ _ bz) ((cong _ _ _ _).mp mz)
      ((cong _ _ _ _).mp ez) leg ((cong _ _ _ _).mp hb).symm
  -- The same reflected point r₂ works at q for both p and A.
  have aw : d A (i r) = d (i u) (i w) :=
    compare _ _ _ _ _ _ _ _ (bet _ _ _ b₂) ((cong _ _ _ _).mp m₂) (radial _ _ e₂)
      (bet _ _ _ bw) ((cong _ _ _ _).mp mw) ((cong _ _ _ _).mp ew)
      (aq.trans ((cong _ _ _ _).mp hab)) ((cong _ _ _ _).mp hc).symm
  have al : d A (i r) = d (i s) (i l) :=
    compare _ _ _ _ _ _ _ _ br mr er (bet _ _ _ bl) ((cong _ _ _ _).mp ml)
      ((cong _ _ _ _).mp el) (leg.trans ((cong _ _ _ _).mp ha)) ((cong _ _ _ _).mp hbc)
  exact (cong _ _ _ _).mpr (aw.symm.trans al)

universe u

/-- Close a small set of points under the two constructions that require
witnesses. A common finite stage contains the arguments of either one. -/
lemma closePoints {P : Type u} (g : TarskiPlane P) (s : Set P) [Small.{0} s] :
    ∃ t : Set P, Small.{0} t ∧ s ⊆ t ∧
      (∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, ∀ d ∈ t,
        ∃ x ∈ t, g.bet a b x ∧ g.congruent b x c d) ∧
      (∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, ∀ p ∈ t, ∀ q ∈ t,
        g.bet a p c → g.bet b q c → ∃ x ∈ t, g.bet p x b ∧ g.bet q x a) := by
  classical
  have pasch : ∀ a b c p q, ∃ x,
      g.bet a p c → g.bet b q c → g.bet p x b ∧ g.bet q x a := by
    intro a b c p q
    by_cases h : g.bet a p c ∧ g.bet b q c
    · obtain ⟨x, hx⟩ := g.innerPasch a b c p q h.1 h.2
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨a, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
  let step (t : Set P) : Set P :=
    t ∪ (Set.range (fun v : t × t × t × t =>
      (g.segmentConstruction v.1 v.2.1 v.2.2.1 v.2.2.2).choose) ∪
      Set.range (fun v : t × t × t × t × t =>
        (pasch v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2).choose))
  let stages : ℕ → Set P := Nat.rec s (fun _ t => step t)
  have inc : Monotone stages :=
    monotone_nat_of_le_succ fun _ => Set.subset_union_left
  have size : ∀ n, Small.{0} ↥(stages n) := by
    intro n
    induction n with
    | zero => exact (inferInstance : Small.{0} s)
    | succ n ih =>
      change Small.{0} ↥(step (stages n))
      unfold step
      exact @small_union _ _ _ ih (@small_union _ _ _
        (@small_range _ _ _ (by infer_instance)) (@small_range _ _ _ (by infer_instance)))
  let t := ⋃ n, stages n
  have common : ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, ∀ p ∈ t, ∀ q ∈ t, ∃ n,
      a ∈ stages n ∧ b ∈ stages n ∧ c ∈ stages n ∧ p ∈ stages n ∧ q ∈ stages n := by
    intro a ha b hb c hc p hp q hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hc
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hp
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hq
    let n := i + j + k + l + m
    exact ⟨n, inc (show i ≤ n by unfold n; omega) hi,
      inc (show j ≤ n by unfold n; omega) hj, inc (show k ≤ n by unfold n; omega) hk,
      inc (show l ≤ n by unfold n; omega) hl, inc (show m ≤ n by unfold n; omega) hm⟩
  refine ⟨t, @small_iUnion _ _ _ stages size, Set.subset_iUnion stages 0, ?_, ?_⟩
  · intro a ha b hb c hc d hd
    obtain ⟨n, ha', hb', hc', hd', _⟩ := common a ha b hb c hc d hd d hd
    refine ⟨_, Set.mem_iUnion.mpr ⟨n + 1, ?_⟩, (g.segmentConstruction a b c d).choose_spec⟩
    exact Or.inr (Or.inl ⟨(⟨a, ha'⟩, ⟨b, hb'⟩, ⟨c, hc'⟩, ⟨d, hd'⟩), rfl⟩)
  · intro a ha b hb c hc p hp q hq h₁ h₂
    obtain ⟨n, ha', hb', hc', hp', hq'⟩ := common a ha b hb c hc p hp q hq
    refine ⟨_, Set.mem_iUnion.mpr ⟨n + 1, ?_⟩, (pasch a b c p q).choose_spec h₁ h₂⟩
    exact Or.inr (Or.inr ⟨(⟨a, ha'⟩, ⟨b, hb'⟩, ⟨c, hc'⟩, ⟨p, hp'⟩, ⟨q, hq'⟩), rfl⟩)

/-- Restrict the original relations to a small closed set containing the
given points and a noncollinear triple. -/
lemma subplane {P : Type u} (g : TarskiPlane P) (s : Set P) [Small.{0} s] :
    ∃ (Q : Type) (i : Q → P) (f : TarskiPlane Q), s ⊆ Set.range i ∧
      (∀ x y z, f.bet x y z ↔ g.bet (i x) (i y) (i z)) ∧
      (∀ x y z w, f.congruent x y z w ↔ g.congruent (i x) (i y) (i z) (i w)) := by
  obtain ⟨a, b, c, hn⟩ := g.lowerDimension
  obtain ⟨t, ht, hs, seg, pasch⟩ := closePoints g (insert a (insert b (insert c s)))
  let e := (equivShrink.{0} t).symm
  let i : Shrink.{0} t → P := fun x => (e x).val
  have inj : Function.Injective i := Subtype.val_injective.comp e.injective
  have onto : t ⊆ Set.range i := by
    intro x hx
    obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  have cover := hs.trans onto
  obtain ⟨a', ha⟩ := cover (Set.mem_insert _ _)
  obtain ⟨b', hb⟩ := cover (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨c', hc⟩ := cover (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have lower : ¬ (g.bet (i a') (i b') (i c') ∨ g.bet (i b') (i c') (i a') ∨
      g.bet (i c') (i a') (i b')) := by rw [ha, hb, hc]; exact hn
  let f : TarskiPlane (Shrink.{0} t) := {
    bet := fun x y z => g.bet (i x) (i y) (i z)
    congruent := fun x y z w => g.congruent (i x) (i y) (i z) (i w)
    congruenceReversal := fun _ _ => g.congruenceReversal _ _
    congruenceTransitivity := fun _ _ _ _ _ _ => g.congruenceTransitivity _ _ _ _ _ _
    congruenceIdentity := fun _ _ _ h => inj (g.congruenceIdentity _ _ _ h)
    segmentConstruction := by
      intro x y z w
      obtain ⟨p, hp, h⟩ := seg _ (e x).property _ (e y).property _ (e z).property _ (e w).property
      obtain ⟨p', rfl⟩ := onto hp
      exact ⟨p', h⟩
    fiveSegments := fun _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ ne =>
      g.fiveSegments _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ (inj.ne ne)
    betweennessIdentity := fun _ _ h => inj (g.betweennessIdentity _ _ h)
    innerPasch := by
      intro x y z p q h₁ h₂
      obtain ⟨w, hw, h⟩ := pasch _ (e x).property _ (e y).property _ (e z).property
        _ (e p).property _ (e q).property h₁ h₂
      obtain ⟨w', rfl⟩ := onto hw
      exact ⟨w', h⟩
    lowerDimension := ⟨a', b', c', lower⟩
    upperDimension := fun _ _ _ _ _ ne => g.upperDimension _ _ _ _ _ (inj.ne ne)
  }
  exact ⟨_, i, f, fun _ h => cover (Or.inr (Or.inr (Or.inr h))),
    fun _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

/-- Transfer the four witnessed triangles to a small plane. Only vertices
and reflection witnesses need to be included in the generating set. -/
lemma transfer (extend : H1) (sas : H2) {P : Type u} (g : TarskiPlane P)
    (x y z u v w p q r s t l : P)
    (ab : RightAngle g x y z) (left : RightAngle g u v w)
    (bc : RightAngle g p q r) (right : RightAngle g s t l)
    (ha : g.congruent x y s t) (hb : g.congruent y z p q)
    (hc : g.congruent v w q r) (hab : g.congruent x z u v)
    (hbc : g.congruent p r t l) : g.congruent u w s l := by
  obtain ⟨z₀, bz, mz, ez⟩ := ab
  obtain ⟨w₀, bw, mw, ew⟩ := left
  obtain ⟨r₀, br, mr, er⟩ := bc
  obtain ⟨l₀, bl, ml, el⟩ := right
  obtain ⟨Q, i, f, cover, bet, cong⟩ :=
    subplane g {x, y, z, z₀, u, v, w, w₀, p, q, r, r₀, s, t, l, l₀}
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at cover
  obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩, ⟨z₁, rfl⟩,
    ⟨u', rfl⟩, ⟨v', rfl⟩, ⟨w', rfl⟩, ⟨w₁, rfl⟩,
    ⟨p', rfl⟩, ⟨q', rfl⟩, ⟨r', rfl⟩, ⟨r₁, rfl⟩,
    ⟨s', rfl⟩, ⟨t', rfl⟩, ⟨l', rfl⟩, ⟨l₁, rfl⟩⟩ := cover
  exact (cong _ _ _ _).mp (skewChain extend sas f x' y' z' u' v' w' p' q' r' s' t' l'
    ⟨z₁, (bet _ _ _).mpr bz, (cong _ _ _ _).mpr mz, (cong _ _ _ _).mpr ez⟩
    ⟨w₁, (bet _ _ _).mpr bw, (cong _ _ _ _).mpr mw, (cong _ _ _ _).mpr ew⟩
    ⟨r₁, (bet _ _ _).mpr br, (cong _ _ _ _).mpr mr, (cong _ _ _ _).mpr er⟩
    ⟨l₁, (bet _ _ _).mpr bl, (cong _ _ _ _).mpr ml, (cong _ _ _ _).mpr el⟩
    ((cong _ _ _ _).mpr ha) ((cong _ _ _ _).mpr hb) ((cong _ _ _ _).mpr hc)
    ((cong _ _ _ _).mpr hab) ((cong _ _ _ _).mpr hbc))

theorem main : H1 → H2 → type_of% @OMA.S_mo_438613.main := by
  intro extend sas P g a b c ab bc left right h₁ h₂ h₃ h₄
  obtain ⟨x, y, z, hxy, ax, byz, abz⟩ := h₁
  obtain ⟨u, v, w, huv, abu, cw, lw⟩ := h₂
  obtain ⟨p, q, r, hpq, bp, cr, bcr⟩ := h₃
  obtain ⟨s, t, l, hst, as₀, bct, rl⟩ := h₄
  have join : ∀ {e f h : Segment P}, CongruentSegments g e f →
      CongruentSegments g e h → CongruentSegments g f h :=
    fun h₁ h₂ => g.congruenceTransitivity _ _ _ _ _ _ h₁ h₂
  have flip : ∀ {e f : Segment P}, CongruentSegments g e f → CongruentSegments g f e := by
    intro e f he
    have rev := g.congruenceReversal e.2 e.1
    exact join he (g.congruenceTransitivity _ _ _ _ _ _ rev rev)
  have diag : CongruentSegments g (u, w) (s, l) :=
    transfer extend sas g x y z u v w p q r s t l hxy huv hpq hst
      (join ax as₀) (join byz bp) (join cw cr) (join abz abu) (join bcr bct)
  exact join (flip (join (flip lw) diag)) (flip rl)

end OMA.R_mo_438613_R2
