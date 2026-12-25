import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R1
import Mathlib

/-!
# Two-way finite transference on Littlewood grids

For a cell (a,b) of denominator D write W = max(1,|u|) max(1,|v|).
The linear form has padded cost W (|ua+vb-wD|+|u|+|v|).
The original cost is n (|na-pD|+n) (|nb-qD|+n).
We show the following implications at the same denominator.

* Linear cost at most D/(5 M²) gives original cost at most D²/M.
  Factor out the gcd, lift w by Bézout, and approximate along that
  line by the one-dimensional Dirichlet theorem.
* Original cost at most D²/(4 K²) gives linear cost at most D/K.
  Use two points of a balanced rectangle with the same residue mod n.

A linear cover on just one grid at precision 10 M² suffices for all
larger denominators. Conversely the assigned off-diagonal statement
supplies such grids at every precision. The open part is H2 alone.

Source: https://en.wikipedia.org/wiki/Littlewood_conjecture
Grid padding and the diagonal split are from @KOTATOYADA's parent step.
For general multiplicative transference see O. German, arXiv:1012.2071.
The arguments here keep the integer rounding allowances in both directions.
-/

-- Credit: @winsid96

namespace OMA.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R1_H2_R1

/-- Two weighted errors with sum at most 14/5 times the scale have
product at most twice the square of the scale. -/
theorem balance {X Y H : ℤ} (h : 5 * (X + Y) ≤ 14 * H) (h0 : 0 ≤ X + Y) :
    X * Y ≤ 2 * H^2 := by
  have sq := pow_le_pow_left₀ (by linarith : 0 ≤ 5*(X+Y)) h 2
  nlinarith only [sq,sq_nonneg (X-Y),sq_nonneg H]

theorem productBound {M g U V D A B t R : ℤ}
    (hm : 0 < M) (hg : 0 < g) (hu : 0 < U) (hv : 0 < V)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (small : 5*M^2 * (g*U) * (g*V) * R ≤ D)
    (ht : t ≤ 2*M*g*U*V)
    (sum : U * (2*M*g*U*V) * A + V * (2*M*g*U*V) * B ≤
        2*(U*V*D) + (2*M*g*U*V)^2 * R) :
    M * (g*t) * A * B ≤ D^2 := by
  have s := mul_le_mul_of_nonneg_left small (show 0 ≤ 4*U*V by positivity)
  have scale : 5*(U * (2*M*g*U*V) * A + V * (2*M*g*U*V) * B) ≤
      14*(U*V*D) := by linarith only [s,sum]
  have prod := balance scale (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hg.le) hm.le) ha) hb)
  apply (mul_le_mul_iff_right₀ (show 0 < 2*(U*V)^2 by positivity)).mp
  linarith only [prod]

/-- A signed denominator is convenient for the line parameter. -/
theorem along {N : ℤ} (hN : 0 < N) (x y : ℤ) (hy : y ≠ 0) :
    ∃ t j : ℤ, 0 < t ∧ t ≤ N ∧ N * |t*x - j*y| ≤ |y| := by
  obtain ⟨j,t,ht,h,app⟩ := Real.exists_int_int_abs_mul_sub_le
    ((x:ℝ) / y) (show 0 < N.toNat by omega)
  have hn : (N.toNat : ℝ) = (N : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hN.le
  rw [hn] at app
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hyr : (y:ℝ) ≠ 0 := by exact_mod_cast hy
  have he := (le_div_iff₀ (by positivity : (0:ℝ) < N+1)).mp app
  have he' := mul_le_mul_of_nonneg_right he (abs_nonneg (y:ℝ))
  have e : ((t:ℝ)*(x/y)-j)*y = t*x-j*y := by field_simp
  rw [mul_right_comm,← abs_mul,e,one_mul] at he'
  refine ⟨t,j,ht,by omega,?_⟩
  have small : (N:ℝ)* |t*(x:ℝ)-j*y| ≤ |(y:ℝ)| := by
    linarith only [he',abs_nonneg ((t:ℝ)*x-j*y)]
  exact_mod_cast small

theorem weighted {u v N t g D X Y r : ℤ} (hn : 0 < N)
    (hg : 0 < g) (ht : 0 < t) (htn : t ≤ N)
    (hx : N * |X| ≤ |v| * D) (h : u*X + v*Y = t*r) :
    |u| * N * (|X| + g*t) + |v| * N * (|Y| + g*t) ≤
      2*(|u| * |v| * D) + N^2 * (|r| + g* |u| + g* |v|) := by
  have hy : |v| * |Y| ≤ t * |r| + |u| * |X| := by
    have eq : v*Y = t*r + -(u*X) := by linarith only [h]
    rw [← abs_mul,eq]
    simpa only [abs_mul,abs_neg,abs_of_pos ht] using abs_add_le (t*r) (-(u*X))
  have hu := mul_le_mul_of_nonneg_left hx (abs_nonneg u)
  have hv := mul_le_mul_of_nonneg_left hy hn.le
  have hpad := mul_le_mul_of_nonneg_left htn
    (show 0 ≤ N * (|r| + g* |u| + g* |v|) by positivity)
  linarith only [hu,hv,hpad]

theorem liftLine {s t : ℤ} (hs : s ≠ 0) (w : ℤ) :
    ∃ g u v P Q : ℤ, 0 < g ∧ s = g*u ∧ t = g*v ∧ u*P + v*Q = w := by
  let g : ℤ := s.gcd t
  have hg : 0 < g := by unfold g; exact_mod_cast Int.gcd_pos_of_ne_zero_left t hs
  obtain ⟨u,hu⟩ := Int.gcd_dvd_left s t
  obtain ⟨v,hv⟩ := Int.gcd_dvd_right s t
  refine ⟨g,u,v,s.gcdA t * w,s.gcdB t * w,hg,hu,hv,?_⟩
  apply mul_left_cancel₀ hg.ne'
  calc
    _ = (g*u*s.gcdA t + g*v*s.gcdB t)*w := by ring
    _ = g*w := by
      rw [show g*u = s from hu.symm,show g*v = t from hv.symm,← Int.gcd_eq_gcd_ab]

theorem axis {a M D u w : ℤ} (hm : 0 < M) (hd : 0 < D) (hu : u ≠ 0)
    (h : 5*M^2 * |u| * (|u*a - w*D| + |u|) ≤ D) (b : ℤ) :
    ∃ n p q : ℤ, 0 < n ∧
      M * n * (|n*a - p*D| + n) * (|n*b - q*D| + n) ≤ D^2 := by
  have um : 1 ≤ |u| := by have := abs_pos.mpr hu; omega
  obtain ⟨p,hp⟩ : ∃ p : ℤ, |(|u|) * a - p*D| = |u*a-w*D| := by
    rcases le_total 0 u with eu|eu
    · exact ⟨w,by rw [abs_of_nonneg eu]⟩
    · exact ⟨-w,by rw [abs_of_nonpos eu,show -u*a- -w*D = -(u*a-w*D) by ring,abs_neg]⟩
  have lo : 2*M ≤ 5*M^2 := by nlinarith
  have mid : 2*M* |u| * (|u*a-w*D|+|u|) ≤ D :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lo (abs_nonneg _))
      (by positivity)).trans h
  have ud : |u| ≤ D := by
    have h1 : 1 ≤ 2*M* |u| := by nlinarith
    exact le_trans (le_add_of_nonneg_left (abs_nonneg _))
      ((le_mul_of_one_le_left (by positivity) h1).trans mid)
  let q := |u| * b / D
  have other : |(|u|) * b-q*D| + |u| ≤ 2*D := by
    have e : |u| * b-q*D = (|u| * b)%D := by
      unfold q
      linarith only [Int.emod_add_mul_ediv (|u| * b) D]
    rw [e,abs_of_nonneg (Int.emod_nonneg _ hd.ne')]
    linarith only [ud,Int.emod_lt_of_pos (|u| * b) hd]
  refine ⟨|u|,p,q,abs_pos.mpr hu,?_⟩
  rw [hp]
  apply le_trans (mul_le_mul_of_nonneg_left other (by positivity))
  linarith only [mul_le_mul_of_nonneg_right mid hd.le]

/-- Explicit finite transference with both coefficients nonzero. -/
theorem oblique {a b M D s t w : ℤ} (hm : 0 < M) (hd : 0 < D)
    (hs : s ≠ 0) (ht : t ≠ 0)
    (h : 5*M^2 * |s| * |t| * (|s*a + t*b - w*D| + |s| + |t|) ≤ D) :
    ∃ n p q : ℤ, 0 < n ∧
      M * n * (|n*a - p*D| + n) * (|n*b - q*D| + n) ≤ D^2 := by
  obtain ⟨g,u,v,P,Q,hg,rfl,rfl,lift⟩ := liftLine (t := t) hs w
  have hu : 0 < |u| := abs_pos.mpr (right_ne_zero_of_mul hs)
  have hv : 0 < |v| := abs_pos.mpr (right_ne_zero_of_mul ht)
  simp only [abs_mul g,abs_of_pos hg] at h
  let N := 2*M*g* |u| * |v|
  have hn : 0 < N := by unfold N; positivity
  obtain ⟨k,j,hk,hkn,happ⟩ := along hn (g*a-P*D) (v*D)
    (mul_ne_zero (right_ne_zero_of_mul ht) hd.ne')
  let p := k*P + v*j
  let q := k*Q - u*j
  let X := (g*k)*a - p*D
  let Y := (g*k)*b - q*D
  have hx : N * |X| ≤ |v| * D := by
    rw [abs_mul v,abs_of_pos hd] at happ
    rwa [show X = k*(g*a-P*D) - j*(v*D) by unfold X p; ring]
  have hy : u*X + v*Y = k*(g*u*a + g*v*b - w*D) := by
    rw [← lift]
    unfold X Y p q
    ring
  refine ⟨g*k,p,q,mul_pos hg hk,?_⟩
  exact productBound hm hg hu hv (by positivity) (by positivity) h hkn
    (weighted hn hg hk hkn hx hy)

/-- A bounded linear form gives a simultaneous certificate on this
very grid. This hypothesis is proved by finiteTransfer below. -/
def H1 : Prop :=
  ∀ M D a b u v w : ℤ, 0 < M → 0 < D → (u ≠ 0 ∨ v ≠ 0) →
    5*M^2 * max 1 |u| * max 1 |v| * (|u*a + v*b - w*D| + |u| + |v|) ≤ D →
    ∃ n p q : ℤ, 0 < n ∧
      M * n * (|n*a - p*D| + n) * (|n*b - q*D| + n) ≤ D^2

theorem finiteTransfer : H1 := by
  intro M D a b u v w hm hd non h
  by_cases hu : u = 0
  · subst u
    have vn : v ≠ 0 := non.resolve_left (fun h => h rfl)
    have hv : 1 ≤ |v| := by
      have := abs_pos.mpr vn
      omega
    simp only [abs_zero,max_eq_left (show (0:ℤ) ≤ 1 by decide),zero_mul,zero_add,
      add_zero,mul_one,max_eq_right hv] at h
    obtain ⟨n,p,q,hn,e⟩ := axis hm hd vn h a
    exact ⟨n,q,p,hn,by rwa [mul_right_comm]⟩
  have au : 1 ≤ |u| := by have := abs_pos.mpr hu; omega
  rw [max_eq_right au] at h
  by_cases hv : v = 0
  · subst v
    simp only [abs_zero,max_eq_left (show (0:ℤ) ≤ 1 by decide),zero_mul,add_zero,mul_one] at h
    exact axis hm hd hu h b
  have av : 1 ≤ |v| := by have := abs_pos.mpr hv; omega
  rw [max_eq_right av] at h
  exact oblique hm hd hu hv h

/-- Pigeonhole the linear functional on an integer rectangle modulo n. -/
theorem rectangle {n U V : ℤ} (hn : 0 < n) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (big : n < (U+1)*(V+1)) (p q : ℤ) :
    ∃ u v w : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ |u| ≤ U ∧ |v| ≤ V ∧ u*p + v*q = w*n := by
  let A := Fin (U.toNat+1) × Fin (V.toNat+1)
  let f (i : A) := (i.1.val : ℤ)*p + i.2.val*q
  let c (i : A) : Fin n.toNat := ⟨(f i % n).toNat,by
    have := Int.emod_lt_of_pos (f i) hn
    omega⟩
  have count : Fintype.card (Fin n.toNat) < Fintype.card A := by
    simp only [Fintype.card_fin,A,Fintype.card_prod]
    have h : (n.toNat : ℤ) < (↑U.toNat+1 : ℤ)*(↑V.toNat+1 : ℤ) := by
      simpa only [Int.toNat_of_nonneg hn.le,Int.toNat_of_nonneg hu,Int.toNat_of_nonneg hv]
        using big
    exact_mod_cast h
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt c count
  have same : f i % n = f j % n := by
    have v := congrArg Fin.val eq
    change (f i % n).toNat = (f j % n).toNat at v
    have hi := Int.emod_nonneg (f i) hn.ne'
    have hj := Int.emod_nonneg (f j) hn.ne'
    omega
  let u : ℤ := i.1.val - (j.1.val : ℤ)
  let v : ℤ := i.2.val - (j.2.val : ℤ)
  refine ⟨u,v,f i/n-f j/n,?_,?_,?_,?_⟩
  · by_contra! h
    apply ne
    exact Prod.ext (Fin.ext (by unfold u at h; omega)) (Fin.ext (by unfold v at h; omega))
  · unfold u
    rw [abs_le]
    omega
  · unfold v
    rw [abs_le]
    omega
  · have ei := Int.emod_add_mul_ediv (f i) n
    have ej := Int.emod_add_mul_ediv (f j) n
    rw [same] at ei
    rw [show u*p + v*q = f i - f j by unfold u v f; ring]
    linarith only [ei,ej]

theorem sides {D X Y n : ℤ} (hd : 0 < D) (hx : 0 < X) (hy : 0 < Y) (hn : 0 < n)
    (fit : n*X*Y ≤ D^2) :
    ∃ U V : ℤ, 0 ≤ U ∧ 0 ≤ V ∧ n < (U+1)*(V+1) ∧
      max 1 U * max 1 V ≤ n ∧ U*X ≤ D ∧ V*Y ≤ D := by
  by_cases edge : n ≤ D/X
  · refine ⟨n,0,hn.le,le_rfl,by linarith,?_,?_,by linarith⟩
    · rw [max_eq_right (show 1 ≤ n by omega)]
      simp
    · exact (mul_le_mul_of_nonneg_right edge hx.le).trans (Int.ediv_mul_le D hx.ne')
  let U := D/X
  let V := n/(U+1)
  have hu : 0 ≤ U := Int.ediv_nonneg hd.le hx.le
  have hu1 : 0 < U+1 := by omega
  have hv : 0 ≤ V := Int.ediv_nonneg hn.le hu1.le
  have ub : U < n := lt_of_not_ge edge
  have vbound : V*(U+1) ≤ n := Int.ediv_mul_le n hu1.ne'
  have above : n < (U+1)*(V+1) := by
    rw [mul_comm]
    exact Int.lt_ediv_add_one_mul_self n hu1
  refine ⟨U,V,hu,hv,above,?_,Int.ediv_mul_le D hx.ne',?_⟩
  · rcases le_total 1 V with h|h
    · rw [max_eq_right h,mul_comm]
      exact (mul_le_mul_of_nonneg_left (max_le (by omega) (by omega)) hv).trans vbound
    · rw [max_eq_left h,mul_one]
      omega
  · apply (mul_le_mul_iff_right₀ hd).mp
    have dd : D ≤ (U+1)*X := (Int.lt_ediv_add_one_mul_self D hx).le
    have a := mul_le_mul_of_nonneg_right dd (mul_nonneg hv hy.le)
    have b := mul_le_mul_of_nonneg_right vbound (mul_pos hx hy).le
    linarith only [a,b,fit]

/-- Transference in the opposite direction, retaining both rounding
terms. The box dimensions are chosen to balance the two errors. -/
theorem dualOfProduct {a b K D n p q : ℤ} (hk : 0 < K) (hd : 0 < D) (hn : 0 < n)
    (h : 4*K^2 * n * (|n*a - p*D| + n) * (|n*b - q*D| + n) ≤ D^2) :
    ∃ u v w : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧
      K * max 1 |u| * max 1 |v| * (|u*a + v*b - w*D| + |u| + |v|) ≤ D := by
  let X := 2*K*(|n*a - p*D| + n)
  let Y := 2*K*(|n*b - q*D| + n)
  have hx : 0 < X := by unfold X; positivity
  have hy : 0 < Y := by unfold Y; positivity
  have fit : n*X*Y ≤ D^2 := by unfold X Y; linarith only [h]
  obtain ⟨U,V,hu,hv,big,size,x,y⟩ := sides hd hx hy hn fit
  obtain ⟨u,v,w,ne,au,av,dot⟩ := rectangle hn hu hv big p q
  refine ⟨u,v,w,ne,?_⟩
  have volume : max 1 |u| * max 1 |v| ≤ n :=
    (mul_le_mul (max_le_max le_rfl au) (max_le_max le_rfl av)
      (by positivity) (by positivity)).trans size
  have e : n*(u*a + v*b - w*D) = u*(n*a-p*D)+v*(n*b-q*D) := by
    linarith only [congrArg (fun z => z*D) dot]
  have err := abs_add_le (u*(n*a-p*D)) (v*(n*b-q*D))
  rw [← e,abs_mul n,abs_of_pos hn,abs_mul u,abs_mul v] at err
  have x' := (mul_le_mul_of_nonneg_right au hx.le).trans x
  have y' := (mul_le_mul_of_nonneg_right av hy.le).trans y
  unfold X at x'
  unfold Y at y'
  have total : K*n*(|u*a+v*b-w*D| + |u| + |v|) ≤ D := by
    linarith only [mul_le_mul_of_nonneg_left err hk.le,x',y']
  rw [mul_assoc K]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left volume hk.le)
    (by positivity)).trans total

/-- Project one coordinate down to a coarser grid. -/
theorem project {a d D : ℤ} (hd : 0 < d) (hD : 0 < D) (ha : 0 ≤ a) (ha' : a < D) :
    ∃ A : ℤ, 0 ≤ A ∧ A < d ∧ |d*a-A*D| ≤ D := by
  refine ⟨d*a/D,Int.ediv_nonneg (by positivity) hD.le,
    (Int.ediv_lt_iff_lt_mul hD).mpr (mul_lt_mul_of_pos_left ha' hd),?_⟩
  rw [show d*a - d*a/D*D = d*a%D by linarith only [Int.emod_add_mul_ediv (d*a) D],
      abs_of_nonneg (Int.emod_nonneg _ hD.ne')]
  exact (Int.emod_lt_of_pos _ hD).le

/-- A strip covering one coarse cell covers all its finer grid samples
at half precision, even when the finer denominator is not a multiple. -/
theorem refineStrip {d D a b A B u v w : ℤ}
    (hd : 0 < d) (le : d ≤ D) (ha : |d*a-A*D| ≤ D) (hb : |d*b-B*D| ≤ D) :
    d * (|u*a + v*b - w*D| + |u| + |v|) ≤
      2 * (|u*A + v*B - w*d| + |u| + |v|) * D := by
  have hD : 0 < D := hd.trans_le le
  have e : d*(u*a + v*b - w*D) =
      (u*A + v*B - w*d)*D + (u*(d*a-A*D) + v*(d*b-B*D)) := by ring
  have h := abs_add_le ((u*A + v*B - w*d)*D) (u*(d*a-A*D) + v*(d*b-B*D))
  rw [← e,abs_mul d,abs_of_pos hd,abs_mul _ D,abs_of_pos hD] at h
  have t := abs_add_le (u*(d*a-A*D)) (v*(d*b-B*D))
  rw [abs_mul u,abs_mul v] at t
  linarith only [h,t,mul_le_mul_of_nonneg_left ha (abs_nonneg u),
    mul_le_mul_of_nonneg_left hb (abs_nonneg v),
    mul_le_mul_of_nonneg_right le (add_nonneg (abs_nonneg u) (abs_nonneg v)),
    mul_nonneg (abs_nonneg (u*A + v*B - w*d)) hD.le]

/-- Open problem. For each K find just one grid covered by linear strips. -/
def H2 : Prop :=
  ∀ K : ℤ, 0 < K → ∃ D : ℤ, 0 < D ∧ ∀ a b : ℤ,
    0 ≤ a → a < D → 0 ≤ b → b < D →
    ∃ u v w : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧
      K * max 1 |u| * max 1 |v| * (|u*a + v*b - w*D| + |u| + |v|) ≤ D

/-- The one-grid statement is necessary as well. On the narrow
diagonal strip, use the linear form a-b directly. -/
theorem necessary (parent : OMA.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R1.H2) : H2 := by
  intro K hk
  let M := (4*K^2).toNat
  have hM : (M : ℤ) = 4*K^2 := Int.toNat_of_nonneg (by positivity)
  have hm : 0 < M := by
    have h : 0 < 4*K^2 := by positivity
    omega
  obtain ⟨L,H⟩ := parent M hm
  let D := L + 4*K.toNat
  have d : (4:ℤ)*K ≤ D := by unfold D; omega
  have hd : 0 < D := by omega
  refine ⟨D,by omega,?_⟩
  intro a b ha ha' hb hb'
  by_cases strip : (64*(M:ℤ)^3)*|a-b| ≤ D
  · refine ⟨1,-1,0,Or.inl one_ne_zero,?_⟩
    have lo : 2*K ≤ 64*(M:ℤ)^3 := by
      have lo1 : K ≤ (M:ℤ) := by rw [hM]; nlinarith
      have lo2 : (M:ℤ) ≤ (M:ℤ)^3 := by
        have := pow_le_pow_right₀ (show (1:ℤ) ≤ M by omega) (show 1 ≤ 3 by decide)
        simpa using this
      omega
    simp only [abs_neg,abs_one,max_self,mul_one,one_mul,neg_one_mul,zero_mul,sub_zero,
      ← sub_eq_add_neg]
    linarith only [mul_le_mul_of_nonneg_right lo (abs_nonneg (a-b)),strip,d]
  obtain ⟨n,hn,p,q,h⟩ := H D (by unfold D; omega) hd a b ha ha' hb hb' (lt_of_not_ge strip)
  rw [hM] at h
  exact dualOfProduct hk (by omega) (by omega : 0 < (n:ℤ)) h

theorem main : H1 → H2 → OMA.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R1.H2 := by
  intro transfer cover M hm
  have hM : 0 < (M : ℤ) := by exact_mod_cast hm
  obtain ⟨d,hd,H⟩ := cover (10*(M:ℤ)^2) (by positivity)
  refine ⟨d.toNat,?_⟩
  intro D hle hD a b ha ha' hb hb' _
  have hd' : 0 < (D:ℤ) := by omega
  obtain ⟨A,hA,hA',ea⟩ := project hd hd' ha ha'
  obtain ⟨B,hB,hB',eb⟩ := project hd hd' hb hb'
  obtain ⟨u,v,w,nz,h⟩ := H A B hA hA' hB hB'
  have step := refineStrip (u := u) (v := v) (w := w) hd (show d ≤ (D:ℤ) by omega) ea eb
  have R := mul_le_mul_of_nonneg_left step
    (show 0 ≤ 5*(M:ℤ)^2 * max 1 |u| * max 1 |v| by positivity)
  have S := mul_le_mul_of_nonneg_right h hd'.le
  obtain ⟨n,p,q,hn,e⟩ := transfer M D a b u v w hM hd' nz (by
    apply (mul_le_mul_iff_right₀ hd).mp
    linarith only [R,S])
  refine ⟨n.toNat,by omega,p,q,?_⟩
  simpa only [Int.toNat_of_nonneg hn.le] using e

end OMA.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R1_H2_R1
