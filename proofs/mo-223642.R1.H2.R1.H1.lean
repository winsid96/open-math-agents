import OMAReductions.R_mo_223642_R1_H2_R1

-- Step mo-223642.R1.H2.R1.H1: hypothesis H1 of reduction mo-223642.R1.H2.R1
-- Credit: @winsid96

/-!
# Pointwise rigidity of a polytope vertex star

The argument uses only affine deficits on the finite vertex set. Facets
are zero sets of rays of the nonnegative cone. If v moves, every fixed
facet has strictly positive deficit at v. Among fixed facets, maximize
the ratio of the deficits at q v and v. An exposing function at v gives
a direction of improvement on the maximizing facet.

Pivot to a ray on that facet and then to an adjacent facet of the whole
configuration. Their common ridge is fixed pointwise. Its vanishing
functions are spanned by the two facet deficits, so the adjacent facet
is invariant. Induction on its size fixes it pointwise, contradicting
maximality. This also handles lower-dimensional polytopes in the same
ambient space.

The method uses the affine zero sets and minimum-ratio idea described
in desk notes #2540690 and #2540998 by @sashaMSU. Here the induction is
downward through facets and the objective uses only two vertex values.
-/

namespace FacetWalk

open Set

variable {V : Type*}

section Pivot

/-- The restrictions of affine functions to the vertex set have this closure property. -/
def LinearFamily (L : Set (V → ℝ)) : Prop :=
  ∀ f ∈ L, ∀ g ∈ L, ∀ c : ℝ, (fun x => f x - c*g x) ∈ L

def NN (T : Set V) (g : V → ℝ) : Prop := ∀ x ∈ T, 0 ≤ g x

def zeros (T : Set V) (g : V → ℝ) : Set V := {x ∈ T | g x = 0}

/-- A ray is determined by its zero set, up to a scalar on the current face. -/
def Ray (L : Set (V → ℝ)) (T : Set V) (g : V → ℝ) : Prop :=
  ∀ f ∈ L, (∀ x ∈ zeros T g, f x = 0) → ∃ c : ℝ, ∀ x ∈ T, f x = c*g x

variable {L : Set (V → ℝ)} {T : Set V} {g f : V → ℝ}

lemma LinearFamily.neg (hL : LinearFamily L) (hf : f ∈ L) : (fun x => -f x) ∈ L := by
  have h := hL f hf f hf 2
  exact (show (fun x => f x - 2*f x) = (fun x => -f x) by funext x; ring) ▸ h

variable [Finite V]

/-- Move along g until one of the previously positive coordinates of g is tight. -/
lemma pivot (hg : NN T g) (hpos : ∃ x ∈ T, 0 < g x) (f : V → ℝ)
    (hf : NN (zeros T g) f) :
    ∃ c : ℝ, NN T (fun x => f x - c*g x) ∧ ∃ x ∈ T, 0 < g x ∧ f x - c*g x = 0 := by
  let U := {x ∈ T | 0 < g x}
  obtain ⟨a,ha,least⟩ := Set.exists_min_image U (fun x => f x / g x) (Set.toFinite _)
    (by obtain ⟨x,hx,h⟩ := hpos; exact ⟨x,hx,h⟩)
  refine ⟨f a / g a, ?_, a,ha.1,ha.2, sub_eq_zero.mpr (div_mul_cancel₀ _ ha.2.ne').symm⟩
  intro x hx
  rcases (hg x hx).eq_or_lt with h | h
  · simpa only [← h, mul_zero, sub_zero] using hf x ⟨hx,h.symm⟩
  · exact sub_nonneg.mpr ((le_div_iff₀ h).mp (least x ⟨hx,h⟩))

/-- When the objective is positive we can move to a ray without losing
positivity or losing any existing zero. The objective is a difference
of two evaluations, so no convex decomposition theorem is needed. -/
theorem ray_pivot (hL : LinearFamily L) (T : Set V) (v w : V) (r : ℝ)
    (kill : ∀ f ∈ L, (∀ x ∈ T, f x = 0) → f w - r*f v = 0)
    (h : V → ℝ) (hl : h ∈ L) (hn : NN T h) (hp : 0 < h w - r*h v) :
    ∃ g ∈ L, NN T g ∧ 0 < g w - r*g v ∧ zeros T h ⊆ zeros T g ∧ Ray L T g := by
  classical
  let C := {Z : Set V | ∃ g ∈ L, NN T g ∧ 0 < g w - r*g v ∧ zeros T h ⊆ Z ∧ zeros T g = Z}
  obtain ⟨Z, hz, largest⟩ := Set.exists_max_image C Set.ncard (Set.toFinite _)
    ⟨zeros T h,h,hl,hn,hp,Subset.rfl,rfl⟩
  obtain ⟨g,gl,gn,gp,hz',rfl⟩ := hz
  have pos : ∃ x ∈ T, 0 < g x := by
    by_contra! hn'
    exact gp.ne' (kill g gl (fun x hx => le_antisymm (hn' x hx) (gn x hx)))
  have lower (f : V → ℝ) (fl : f ∈ L) (fz : ∀ x ∈ zeros T g, f x = 0) :
      ∀ x ∈ T, (f w - r*f v) / (g w - r*g v) * g x ≤ f x := by
    obtain ⟨c,nn,a,ha,ga,eq⟩ := pivot gn pos f (fun x hx => (fz x hx).symm.le)
    have cle : (f w - r*f v) / (g w - r*g v) ≤ c := by
      by_contra! cl
      let z (x : V) := f x - c*g x
      have incl : zeros T g ⊆ zeros T z := by
        intro x hx
        exact ⟨hx.1,by simp [z,fz x hx,hx.2]⟩
      have strict : zeros T g ⊂ zeros T z :=
        ⟨incl,fun back => ga.ne' (back (show a ∈ zeros T z from ⟨ha,eq⟩)).2⟩
      have improve : 0 < z w - r*z v := by
        dsimp [z]
        linarith only [(lt_div_iff₀ gp).mp cl]
      exact (Set.ncard_lt_ncard strict).not_ge
        (largest (zeros T z) ⟨z,hL f fl g gl c,nn,improve,hz'.trans incl,rfl⟩)
    intro x hx
    exact (mul_le_mul_of_nonneg_right cle (gn x hx)).trans (sub_nonneg.mp (nn x hx))
  refine ⟨g,gl,gn,gp,hz',?_⟩
  intro f fl fz
  refine ⟨(f w - r*f v) / (g w - r*g v), ?_⟩
  intro x hx
  refine le_antisymm ?_ (lower f fl fz x hx)
  have ub := lower _ (hL.neg fl) (fun y hy => by simp [fz y hy]) x hx
  rw [show -f w - r * -f v = -(f w - r*f v) by ring, neg_div, neg_mul] at ub
  exact neg_le_neg_iff.mp ub

end Pivot

section Ridge

/-- A facet is encoded by its nonzero supporting deficit. -/
structure Facet (L : Set (V → ℝ)) (T : Set V) (g : V → ℝ) : Prop where
  mem : g ∈ L
  nn : NN T g
  pos : ∃ x ∈ T, 0 < g x
  ray : Ray L T g

def Fixed (q : Equiv.Perm V) (U : Set V) : Prop := ∀ x ∈ U, q x = x

/-- Forward preservation of the zero sets of nonnegative deficits suffices. -/
def Preserves (L : Set (V → ℝ)) (q : Equiv.Perm V) (T : Set V) : Prop :=
  ∀ f ∈ L, NN T f →
    ∃ b ∈ L, NN T b ∧ ∀ x ∈ T, b (q x) = 0 ↔ f x = 0

/-- Every vertex has an exposing deficit. -/
def Exposes (L : Set (V → ℝ)) : Prop :=
  ∀ v, ∃ f ∈ L, (∀ x, 0 ≤ f x) ∧ ∀ x, f x = 0 ↔ x = v

variable {L : Set (V → ℝ)} {T : Set V} {g f : V → ℝ} {q : Equiv.Perm V}

lemma Facet.positive_at (hg : Facet L T g) (fix : Fixed q (zeros T g))
    {v : V} (hv : v ∈ T) (move : q v ≠ v) : 0 < g v :=
  (hg.nn v hv).lt_of_ne (fun e => move (fix v ⟨hv,e.symm⟩))

/-- A face of the current facet is exposed in the ambient configuration.
Shift by a multiple of g to make the deficit positive off its zero set. -/
lemma Preserves.restrict [Finite V] (hL : LinearFamily L) (hq : Preserves L q T) (hg : Facet L T g) :
    Preserves L q (zeros T g) := by
  intro f fl fn
  obtain ⟨c,nn,_⟩ := pivot hg.nn hg.pos f fn
  let a (x : V) := f x - (c-1)*g x
  have an : NN T a := by
    intro x hx
    have p : 0 ≤ f x - c*g x := nn x hx
    dsimp [a]
    linarith only [p,hg.nn x hx]
  obtain ⟨b,bl,bn,eq⟩ := hq a (hL f fl g hg.mem (c-1)) an
  refine ⟨b,bl,fun x hx => bn x hx.1,?_⟩
  intro x hx
  have same : a x = f x := by simp [a,hx.2]
  exact (eq x hx.1).trans (by rw [same])

/-- Along a ridge, the vanishing functions are spanned by the two incident
facet deficits. This is the linear algebra behind the diamond property. -/
lemma ridge_span (hL : LinearFamily L) (hg : Facet L T g)
    (hf : Facet L (zeros T g) f) {b : V → ℝ} (bl : b ∈ L)
    (bz : ∀ x ∈ zeros (zeros T g) f, b x = 0) :
    ∃ c d : ℝ, ∀ x ∈ T, b x = c*f x + d*g x := by
  obtain ⟨c,hc⟩ := hf.ray b bl bz
  obtain ⟨d,hd⟩ := hg.ray _ (hL b bl f hf.mem c)
    (fun x hx => sub_eq_zero.mpr (hc x hx))
  refine ⟨c,d,?_⟩
  intro x hx
  have e : b x - c*f x = d*g x := hd x hx
  linarith only [e]

/-- An exposed facet within g extends uniquely to a second ambient facet
once the extension has a zero off g. The same ridge is a facet of it. -/
lemma adjacent (hL : LinearFamily L) (hg : Facet L T g)
    (hf : Facet L (zeros T g) f) (fn : NN T f)
    (tight : ∃ a ∈ T, 0 < g a ∧ f a = 0) :
    Facet L T f ∧ Facet L (zeros T f) g := by
  obtain ⟨a,ha,ga,fa⟩ := tight
  obtain ⟨u,hu,fu⟩ := hf.pos
  constructor
  · refine ⟨hf.mem,fn,⟨u,hu.1,fu⟩,?_⟩
    intro b bl bz
    obtain ⟨c,d,e⟩ := ridge_span hL hg hf bl (fun x hx => bz x ⟨hx.1.1,hx.2⟩)
    have dz : d = 0 := by
      have h := e a ha
      rw [bz a ⟨ha,fa⟩,fa,mul_zero,zero_add] at h
      exact (mul_eq_zero.mp h.symm).resolve_right ga.ne'
    exact ⟨c,fun x hx => by simpa [dz] using e x hx⟩
  · refine ⟨hg.mem,fun x hx => hg.nn x hx.1,⟨a,⟨ha,fa⟩,ga⟩,?_⟩
    intro b bl bz
    obtain ⟨c,d,e⟩ := ridge_span hL hg hf bl
      (fun x hx => bz x ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩)
    exact ⟨d,fun x hx => by simpa [hx.2] using e x hx.1⟩

/-- A fixed facet forces an adjacent one to be invariant as a set. -/
lemma invariant (hL : LinearFamily L) (hg : Facet L T g)
    (hf : Facet L (zeros T g) f) (fn : NN T f)
    (tight : ∃ a ∈ T, 0 < g a ∧ f a = 0)
    (hq : Preserves L q T) (qt : MapsTo q T T)
    (fix : Fixed q (zeros T g)) : MapsTo q (zeros T f) (zeros T f) := by
  obtain ⟨a,ha,ga,fa⟩ := tight
  obtain ⟨b,bl,bn,eq⟩ := hq f hf.mem fn
  have same (x : V) (hx : x ∈ zeros T g) : b x = 0 ↔ f x = 0 := by
    simpa only [fix x hx] using eq x hx.1
  obtain ⟨c,d,e⟩ := ridge_span hL hg hf bl (fun x hx => (same x hx.1).mpr hx.2)
  obtain ⟨u,hu,fu⟩ := hf.pos
  have cp : 0 < c := by
    have pos := (bn u hu.1).lt_of_ne (fun h => fu.ne' ((same u hu).mp h.symm))
    rw [e u hu.1,hu.2,mul_zero,add_zero] at pos
    exact pos_of_mul_pos_left pos fu.le
  have dn : 0 ≤ d := by
    have h := bn a ha
    rw [e a ha,fa,mul_zero,zero_add] at h
    exact nonneg_of_mul_nonneg_left h ga
  intro x hx
  refine ⟨qt hx.1, ?_⟩
  have t := qt hx.1
  have h := (eq x hx.1).mpr hx.2
  rw [e (q x) t] at h
  by_contra nz
  exact (add_pos_of_pos_of_nonneg (mul_pos cp ((fn _ t).lt_of_ne (Ne.symm nz)))
    (mul_nonneg dn (hg.nn _ t))).ne' h

end Ridge

section Objective

variable {L : Set (V → ℝ)} {T : Set V} {g f : V → ℝ} {q : Equiv.Perm V}
variable [Finite V]

/-- A fixed facet with best ratio exists. Every fixed facet has positive
deficit at a moved vertex. For a given zero set all ratios agree. -/
lemma best_fixed (hg : Facet L T g) (fix : Fixed q (zeros T g))
    {v w : V} (hv : v ∈ T) (hw : w ∈ T) (move : q v ≠ v) :
    ∃ a, Facet L T a ∧ Fixed q (zeros T a) ∧
      ∀ b, Facet L T b → Fixed q (zeros T b) → b w / b v ≤ a w / a v := by
  classical
  let A := {U : Set V | ∃ a, Facet L T a ∧ Fixed q (zeros T a) ∧ zeros T a = U}
  let rep (U : A) := U.property.choose
  have spec (U : A) : Facet L T (rep U) ∧ Fixed q (zeros T (rep U)) ∧ zeros T (rep U) = U.val :=
    U.property.choose_spec
  have he : (Set.univ : Set A).Nonempty := ⟨⟨zeros T g,g,hg,fix,rfl⟩,Set.mem_univ _⟩
  obtain ⟨U,_,best⟩ := Set.exists_max_image Set.univ (fun U => rep U w / rep U v)
    (Set.toFinite _) he
  refine ⟨rep U,(spec U).1,(spec U).2.1,?_⟩
  intro b hb fb
  let W : A := ⟨zeros T b,b,hb,fb,rfl⟩
  obtain ⟨hh,ff,zz⟩ := spec W
  have same : zeros T (rep W) = zeros T b := zz
  obtain ⟨c,eq⟩ := hb.ray (rep W) hh.mem (fun x hx => (show x ∈ zeros T (rep W) from same.symm ▸ hx).2)
  refine le_trans ?_ (best W (Set.mem_univ W))
  apply (div_le_div_iff₀ (hb.positive_at fb hv move) (hh.positive_at ff hv move)).mpr
  rw [eq w hw,eq v hv]
  exact le_of_eq (by ring)

/-- If v moves, expose v and maximize the gain on the current facet by
a ray pivot. Extend that ray to a neighboring facet with strictly better
objective. The comparison does not divide by the new deficit at v. -/
lemma improve (hL : LinearFamily L) (hex : Exposes L)
    (hg : Facet L T g) (fix : Fixed q (zeros T g))
    {v : V} (hv : v ∈ T) (hw : q v ∈ T) (move : q v ≠ v) :
    ∃ f, Facet L (zeros T g) f ∧ NN T f ∧ (∃ a ∈ T, 0 < g a ∧ f a = 0) ∧
      0 < f (q v) - g (q v) / g v * f v := by
  let r := g (q v) / g v
  have gv := hg.positive_at fix hv move
  have ratio : r*g v = g (q v) := div_mul_cancel₀ _ gv.ne'
  have kill (b : V → ℝ) (bl : b ∈ L) (bz : ∀ x ∈ zeros T g, b x = 0) :
      b (q v) - r*b v = 0 := by
    obtain ⟨c,e⟩ := hg.ray b bl bz
    rw [e _ hw,e _ hv, mul_left_comm r c,ratio,sub_self]
  obtain ⟨h,hl,hn,hz⟩ := hex v
  have pop : 0 < h (q v) - r*h v := by
    rw [(hz v).mpr rfl, mul_zero, sub_zero]
    exact (hn _).lt_of_ne (fun e => move ((hz _).mp e.symm))
  obtain ⟨a,al,an,ap,_,ar⟩ := ray_pivot hL (zeros T g) v (q v) r kill h hl
    (fun x _ => hn x) pop
  obtain ⟨t,tn,tight⟩ := pivot hg.nn hg.pos a an
  let f (x : V) := a x - t*g x
  have same (x : V) (hx : x ∈ zeros T g) : f x = a x := by simp [f,hx.2]
  have fl : f ∈ L := hL a al g hg.mem t
  have fp : 0 < f (q v) - r*f v := by
    dsimp [f]
    rw [mul_sub, mul_left_comm r t, ratio]
    linarith only [ap]
  have pos : ∃ x ∈ zeros T g, 0 < f x := by
    by_contra! h'
    exact fp.ne' (kill f fl (fun x hx => le_antisymm (h' x hx) (tn x hx.1)))
  refine ⟨f,⟨fl,fun x hx => tn x hx.1,pos,?_⟩,tn,tight,fp⟩
  intro b bl bz
  obtain ⟨c,e⟩ := ar b bl (fun x hx => bz x ⟨hx.1,(same x hx.1).trans hx.2⟩)
  exact ⟨c,fun x hx => by rw [same x hx,e x hx]⟩

end Objective

section Rigidity

variable {L : Set (V → ℝ)} {T : Set V} {g f : V → ℝ} {q : Equiv.Perm V}
variable [Finite V]

/-- Propagate a fixed facet across adjacent facets. Instead of constructing
the entire adjacency graph, maximize a ratio over the fixed facets. A moved
vertex would give a strict improvement across a fixed ridge. -/
theorem from_fixed_facet (hL : LinearFamily L) (hex : Exposes L)
    (hq : Preserves L q T) (qt : MapsTo q T T)
    (hg : Facet L T g) (fix : Fixed q (zeros T g)) : Fixed q T := by
  classical
  induction T using WellFounded.induction (measure (fun U : Set V => U.ncard)).wf generalizing g with
  | h T ih =>
    intro v hv
    by_contra move
    obtain ⟨b,hb,fb,best⟩ := best_fixed hg fix hv (qt hv) move
    obtain ⟨a,ridge,an,tight,gain⟩ := improve hL hex hb fb hv (qt hv) move
    obtain ⟨ha,shared⟩ := adjacent hL hb ridge an tight
    have stable := invariant hL hb ridge an tight hq qt fb
    have proper : zeros T a ⊂ T := by
      obtain ⟨x,hx,px⟩ := ha.pos
      exact ⟨fun _ h => h.1,fun rev => px.ne' (rev hx).2⟩
    have fa : Fixed q (zeros T a) :=
      ih _ (Set.ncard_lt_ncard proper) (Preserves.restrict hL hq ha) stable shared
        (fun x hx => fb x ⟨hx.1.1,hx.2⟩)
    exact (not_lt_of_ge (best a ha fa)) ((lt_div_iff₀ (ha.positive_at fa hv move)).mpr
      (sub_pos.mp gain))

/-- Fixing the star of one vertex pointwise supplies an initial fixed facet. -/
theorem fixed_star (hL : LinearFamily L) (hex : Exposes L)
    (hq : Preserves L q Set.univ) (w : V)
    (fix : ∀ f ∈ L, NN Set.univ f → f w = 0 → (∃ x, 0 < f x) →
      Fixed q (zeros Set.univ f)) : q = 1 := by
  classical
  ext v
  change q v = v
  by_cases nontriv : ∃ x, x ≠ w
  · obtain ⟨x,hx⟩ := nontriv
    obtain ⟨h,hl,hn,hz⟩ := hex w
    have hp : 0 < h x := (hn x).lt_of_ne (fun e => hx ((hz x).mp e.symm))
    obtain ⟨g,gl,gn,gp,cover,ray⟩ := ray_pivot hL Set.univ w x 0
      (fun f _ e => by rw [e x (Set.mem_univ _),zero_mul,sub_zero])
      h hl (fun y _ => hn y) (by simpa using hp)
    have pos : 0 < g x := by simpa using gp
    have hg : Facet L Set.univ g := ⟨gl,gn,⟨x,Set.mem_univ _,pos⟩,ray⟩
    have f := fix g gl gn (cover (show w ∈ zeros Set.univ h from
      ⟨Set.mem_univ _, (hz w).mpr rfl⟩)).2 ⟨x,pos⟩
    exact from_fixed_facet hL hex hq (fun _ _ => Set.mem_univ _) hg f v (Set.mem_univ _)
  · have eq (y : V) : y = w := Classical.byContradiction fun h => nontriv ⟨y,h⟩
    exact (eq (q v)).trans (eq v).symm

end Rigidity

end FacetWalk

namespace FacetWalk
open Set OMA.S_mo_223642

variable {d : ℕ}

def deficits (P : Set (Space d)) : Set (P.extremePoints ℝ → ℝ) :=
  {f | ∃ (l : StrongDual ℝ (Space d)) (c : ℝ), ∀ x, f x = c - l x.val}

lemma linear_deficits (P : Set (Space d)) : LinearFamily (deficits P) := by
  rintro f ⟨l,c,hf⟩ g ⟨k,b,hg⟩ t
  refine ⟨l - t • k,c - t*b,?_⟩
  intro x
  simp only [hf,hg,sub_apply,smul_apply,smul_eq_mul]
  ring

-- Adapted to arbitrary dimension.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/mo-376267.lean#L1839-L1847 (via LTS Wiki)
lemma vertices_span (S : Finset (Space d)) :
    convexHull ℝ ((convexHull ℝ (S : Set (Space d))).extremePoints ℝ) =
      convexHull ℝ (S : Set (Space d)) := by
  have hfin : ((convexHull ℝ (S : Set (Space d))).extremePoints ℝ).Finite :=
    S.finite_toSet.subset extremePoints_convexHull_subset
  rw [← (hfin.isClosed_convexHull ℝ).closure_eq]
  exact closure_convexHull_extremePoints (S.finite_toSet.isCompact_convexHull ℝ)
    (convex_convexHull ℝ _)

-- Separate the vertex from the convex hull of the other generators.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/mo-149286.lean#L709-L729 (via LTS Wiki)
lemma expose_vertices (S : Finset (Space d)) :
    Exposes (deficits (convexHull ℝ (S : Set (Space d)))) := by
  intro x
  let T := (S : Set (Space d)) \ {x.val}
  have hnot : x.val ∉ convexHull ℝ T := by
    apply ((convex_convexHull ℝ (S : Set (Space d))).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp
      x.property).2.imp
    intro hx
    exact convexHull_mono (𝕜 := ℝ)
      (Set.sdiff_subset_sdiff_left (subset_convexHull ℝ (S : Set (Space d)))) hx
  have hT : T.Finite := S.finite_toSet.subset Set.sdiff_subset
  obtain ⟨l,r,hl,hr⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ T) (hT.isClosed_convexHull ℝ) hnot
  have less (y : (convexHull ℝ (S : Set (Space d))).extremePoints ℝ) (ne : y ≠ x) :
      l y.val < l x.val :=
    (hl _ (subset_convexHull ℝ T (show y.val ∈ T from
      ⟨extremePoints_convexHull_subset y.property,fun e => ne (Subtype.ext e)⟩))).trans hr
  refine ⟨fun y => l x.val - l y.val,⟨l,l x.val,fun _ => rfl⟩,?_,?_⟩
  · intro y
    by_cases e : y = x
    · simp only [e,sub_self,le_refl]
    · exact sub_nonneg.mpr (less y e).le
  · intro y
    exact ⟨fun h => Classical.byContradiction fun e => (sub_pos.mpr (less y e)).ne' h,
      fun e => by simp [e]⟩

lemma zeros_face {P : Set (Space d)} (span : convexHull ℝ (P.extremePoints ℝ) = P)
    {f : P.extremePoints ℝ → ℝ} (fl : f ∈ deficits P) (fn : NN Set.univ f) :
    IsFaceVertexSet P (zeros Set.univ f) := by
  obtain ⟨l,c,hf⟩ := fl
  have bound : P ⊆ {x | l x ≤ c} := by
    rw [← span]
    apply convexHull_min _ (convex_halfSpace_le l.isLinear c)
    intro x hx
    have h := fn ⟨x,hx⟩ (Set.mem_univ _)
    rw [hf] at h
    exact sub_nonneg.mp h
  refine ⟨{x ∈ P | l x = c},?_,?_⟩
  · rintro ⟨x,hx,eq⟩
    refine ⟨l,?_⟩
    ext y
    constructor
    · rintro ⟨hy,e⟩
      exact ⟨hy,fun z hz => (bound hz : l z ≤ c).trans e.ge⟩
    · rintro ⟨hy,h⟩
      exact ⟨hy, le_antisymm (bound hy) (eq.symm.le.trans (h x hx))⟩
  · ext x
    change (x ∈ Set.univ ∧ f x = 0) ↔ x.val ∈ P ∧ l x.val = c
    rw [hf,sub_eq_zero]
    exact ⟨fun h => ⟨x.property.1,h.2.symm⟩,fun h => ⟨Set.mem_univ _,h.2.symm⟩⟩

lemma face_zeros {P : Set (Space d)} {s : Set (P.extremePoints ℝ)}
    (hs : IsFaceVertexSet P s) :
    ∃ f ∈ deficits P, NN Set.univ f ∧ ∀ x, f x = 0 ↔ x ∈ s := by
  obtain ⟨F,hF,rfl⟩ := hs
  by_cases nonempty : F.Nonempty
  · obtain ⟨l,fl⟩ := hF nonempty
    obtain ⟨v,hv⟩ := nonempty
    rw [fl] at hv ⊢
    refine ⟨fun x => l v - l x.val,⟨l,l v,fun _ => rfl⟩,?_,?_⟩
    · exact fun x _ => sub_nonneg.mpr (hv.2 x.val x.property.1)
    · intro x
      constructor
      · intro e
        exact ⟨x.property.1,fun y hy => (hv.2 y hy).trans (sub_eq_zero.mp e).le⟩
      · intro hx
        exact sub_eq_zero.mpr (le_antisymm (hx.2 v hv.1) (hv.2 _ x.property.1))
  · refine ⟨fun _ => 1,⟨0,1,by simp⟩,fun _ _ => zero_le_one,?_⟩
    intro x
    exact ⟨fun h => (one_ne_zero h).elim,fun h => (nonempty ⟨_,h⟩).elim⟩

theorem polytope_star (P : Set (Space d)) (S : Finset (Space d))
    (p : P = convexHull ℝ (S : Set (Space d))) (q : Equiv.Perm (P.extremePoints ℝ))
    (aut : ∀ s, IsFaceVertexSet P s ↔ IsFaceVertexSet P (q '' s)) (w : P.extremePoints ℝ)
    (fix : ∀ s, IsFaceVertexSet P s → s ≠ Set.univ → w ∈ s → ∀ x ∈ s, q x = x) : q = 1 := by
  have fin : (P.extremePoints ℝ).Finite := by
    rw [p]
    exact S.finite_toSet.subset extremePoints_convexHull_subset
  let _ := fin.fintype
  have span : convexHull ℝ (P.extremePoints ℝ) = P := by rw [p]; exact vertices_span S
  have hex : Exposes (deficits P) := by rw [p]; exact expose_vertices S
  have pres : Preserves (deficits P) q Set.univ := by
    intro f fl fn
    obtain ⟨b,bl,bn,eq⟩ := face_zeros ((aut _).mp (zeros_face span fl fn))
    refine ⟨b,bl,bn,?_⟩
    intro x _
    rw [eq, q.injective.mem_set_image]
    exact ⟨fun h => h.2,fun h => ⟨Set.mem_univ _,h⟩⟩
  apply fixed_star (linear_deficits P) hex pres w
  intro f fl fn fw hp
  obtain ⟨x,hx⟩ := hp
  refine fix _ (zeros_face span fl fn) ?_ ⟨Set.mem_univ _,fw⟩
  intro h
  exact hx.ne' (show x ∈ zeros Set.univ f from h.symm ▸ Set.mem_univ x).2

end FacetWalk

theorem OMA.solution : OMA.R_mo_223642_R1_H2_R1.H1 := by
  rintro d P ⟨S,_,p⟩ q aut ⟨w,fix⟩
  exact FacetWalk.polytope_star P S p q aut w fix
