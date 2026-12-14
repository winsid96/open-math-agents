import OMAReductions.R_arxiv_1811_10503_R2_H2_R1_H1_R1_H1_R1

-- Reduction arxiv-1811.10503.R2.H2.R1.H1.R1.H1.R1.H2.R1 of step arxiv-1811.10503.R2.H2.R1.H1.R1.H1.R1.H2
-- Credit: @winsid96

namespace OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# Product matchings in the dense and sparse ranges

Write p-1 = 2^q m with m odd. For any two lists of distinct elements in
the prime field, the first list suffices to obtain a matching if

* it consists of nonzero elements with distinct squares, and
* each value of its 2^q-th powers occurs at most twice.

For the list 1,...,n below p/2 this proves every case with q ≤ 2, as well
as cases with q ≥ 3 such as n = 17, p = 233. The argument lifts the
multiplicative group to algebraic integers. Modulo a prime over two the
only repeated rows occur in disjoint pairs. Extract one row difference
per pair from the permanent and determinant before comparing them.
The normalized determinant has nonzero residue by the Vandermonde formula.

Independently, use the character matrix criterion of Feng, Sun and Xiang
in both directions. If there is no matching, the determinant on one list
times the permanent on the other vanishes for every choice of characters.
This condition also applies above p/2, where the squaring argument fails.

For the dense boundary n = p-3 with (p-1)/2 prime, both lists omit
just two nonzero elements. Translate one omission on each side to zero
in additive coordinates and prescribe the other pair. A cyclic walk
separates the two possible sums over each nonzero first coordinate.
This construction works for arbitrary lists, even with antipodal pairs.

H1 keeps the other dense cases with the character obstructions. H2 keeps
only the sparse cases with a triple in one coset of the Sylow 2-subgroup,
q ≥ 3 and an obstruction on the second list as well.
-/

open Matrix Finset Equiv

section

variable {n : ℕ} {R F : Type*} [CommRing R] [CommRing F]
variable {φ : R →+* F}

theorem half_sum (F : Perm (Fin n) → R) {i j : Fin n} (hne : i ≠ j) :
    ∑ σ, F σ = ∑ σ, if σ i < σ j then F σ + F (σ * swap i j) else 0 := by
  let H (σ : Perm (Fin n)) := if σ i < σ j then F (σ * swap i j) else 0
  have hsum : ∑ σ, H σ = ∑ σ, if σ j < σ i then F σ else 0 := by
    rw [← (Group.mulRight_bijective (swap i j)).sum_comp H]
    apply sum_congr rfl
    intro σ _
    simp [H,mul_assoc]
  have add : (fun σ : Perm (Fin n) => if σ i < σ j then F σ + F (σ * swap i j) else 0) =
      fun σ => (if σ i < σ j then F σ else 0) + H σ := by
    funext σ
    unfold H
    split <;> simp
  rw [add,sum_add_distrib,hsum,← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  rcases lt_or_gt_of_ne (σ.injective.ne hne) with h|h <;> simp [h,h.not_gt]

theorem det_product (x : Fin n → R) : (vandermonde x).det =
    ∏ e ∈ (univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2), (x e.2 - x e.1) := by
  have ho (i : Fin n) : Ioi i = univ.filter (fun j => i < j) := by ext; simp
  rw [det_vandermonde,prod_filter,← univ_product_univ]
  simp only [ho,prod_filter,prod_product]

set_option maxHeartbeats 2500000 in
theorem scaled_vandermonde (h2 : (2 : F) = 0)
    (x : Fin n → R) (E : Finset (Fin n × Fin n))
    (h : (∀ e ∈ E, e.1 < e.2) ∧ ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)
    (hc : ∀ e ∈ E, φ (x e.2 - x e.1) = 0 ∧ ∃ c, 2 = (x e.2 - x e.1)^2 * c) :
    let D := ∏ e ∈ E, (x e.2 - x e.1)
    ∃ u v : R, (vandermonde x).permanent = D * u ∧ (vandermonde x).det = D * v ∧ φ u = φ v := by
  classical
  -- Factor the permutation sums along independent row swaps.
  let Matching (E : Finset (Fin n × Fin n)) : Prop :=
    (∀ e ∈ E, e.1 < e.2) ∧
    ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

  let singleRows (E : Finset (Fin n × Fin n)) : Finset (Fin n) :=
    univ.filter fun i => ∀ e ∈ E, i ≠ e.1 ∧ i ≠ e.2

  have mem_single {E : Finset (Fin n × Fin n)} {i : Fin n} :
      i ∈ singleRows E ↔ ∀ e ∈ E, i ≠ e.1 ∧ i ≠ e.2 := by simp [singleRows]

  let piece (A : Matrix (Fin n) (Fin n) R) (s : R) (σ : Perm (Fin n)) (e : Fin n × Fin n) : R :=
    if σ e.1 < σ e.2 then
      A e.1 (σ e.1) * A e.2 (σ e.2) + s * (A e.1 (σ e.2) * A e.2 (σ e.1))
    else 0

  have paired_sum (A : Matrix (Fin n) (Fin n) R) (s : R) (w : Perm (Fin n) → R)
      (hw : ∀ σ : Perm (Fin n), ∀ i j, i ≠ j → w (σ * swap i j) = w σ * s)
      (E : Finset (Fin n × Fin n)) (h : Matching E) :
      (∑ σ, w σ * ∏ i, A i (σ i)) =
        ∑ σ, w σ * (∏ i ∈ singleRows E, A i (σ i)) * ∏ e ∈ E, piece A s σ e := by
    induction E using Finset.induction_on with
    | empty => simp [singleRows]
    | @insert e S fresh ih =>
      let T := insert e S
      have inT : e ∈ T := mem_insert_self ..
      have sub : S ⊆ T := subset_insert ..
      have lt := (h.1 e inT).ne
      have rest : Matching S :=
        ⟨fun f hf => h.1 f (sub hf),fun f hf g hg => h.2 f (sub hf) g (sub hg)⟩
      have away (f : Fin n × Fin n) (hf : f ∈ S) :
          f.1 ≠ e.1 ∧ f.1 ≠ e.2 ∧ f.2 ≠ e.1 ∧ f.2 ≠ e.2 :=
        h.2 f (sub hf) e inT (fun eq => fresh (eq ▸ hf))
      have joinRows : singleRows S = insert e.1 (insert e.2 (singleRows T)) := by
        ext i
        simp only [mem_single,mem_insert]
        constructor
        · intro hi
          by_cases a : i = e.1
          · exact Or.inl a
          by_cases b : i = e.2
          · exact Or.inr (Or.inl b)
          exact Or.inr (Or.inr (fun f hf => by
            rcases mem_insert.mp hf with rfl|h'
            · exact ⟨a,b⟩
            · exact hi f h'))
        · intro hi f hf
          obtain ⟨a,b,c,d⟩ := away f hf
          rcases hi with rfl|rfl|hi
          · exact ⟨a.symm,c.symm⟩
          · exact ⟨b.symm,d.symm⟩
          · exact hi f (sub hf)
      have left : e.1 ∉ insert e.2 (singleRows T) := by
        rw [mem_insert]
        exact fun h => h.elim lt fun h => (mem_single.mp h e inT).1 rfl
      have right : e.2 ∉ singleRows T := fun h => (mem_single.mp h e inT).2 rfl
      rw [ih rest,half_sum _ lt]
      apply sum_congr rfl
      intro σ _
      let τ := σ * swap e.1 e.2
      have changePair : (∏ f ∈ S, piece A s τ f) = ∏ f ∈ S, piece A s σ f := by
        apply prod_congr rfl
        intro f hf
        obtain ⟨a,b,c,d⟩ := away f hf
        simp only [piece, τ,Perm.mul_apply,swap_apply_of_ne_of_ne a b,swap_apply_of_ne_of_ne c d]
      have changeRest : (∏ i ∈ singleRows T, A i (τ i)) = ∏ i ∈ singleRows T, A i (σ i) := by
        apply prod_congr rfl
        intro i hi
        obtain ⟨a,b⟩ := mem_single.mp hi e inT
        simp only [τ,Perm.mul_apply,swap_apply_of_ne_of_ne a b]
      rw [prod_insert fresh,joinRows]
      simp only [prod_insert left, prod_insert right]
      rw [changePair,changeRest,hw _ _ _ lt]
      simp only [piece,Perm.mul_apply,swap_apply_left,swap_apply_right]
      split <;> ring

  -- Compare values after extracting the product of row differences.
  let Scaled (d a b : R) : Prop :=
    ∃ u v : R, a = d * u ∧ b = d * v ∧ φ u = φ v

  have same {a b : R} (h : φ a = φ b) : Scaled 1 a b :=
    ⟨a, b, (one_mul a).symm, (one_mul b).symm, h⟩

  have zeroPair {d : R} : Scaled d 0 0 := ⟨0, 0, by simp, by simp, rfl⟩

  have addition {d a b c e : R} (h : Scaled d a b) (k : Scaled d c e) : Scaled d (a + c) (b + e) := by
    obtain ⟨u,v,rfl,rfl,h⟩ := h
    obtain ⟨w,z,rfl,rfl,k⟩ := k
    exact ⟨u+w, v+z, by rw [mul_add], by rw [mul_add], by simp only [map_add, h, k]⟩

  have multiply {d t a b c e : R} (h : Scaled d a b) (k : Scaled t c e) :
      Scaled (d * t) (a * c) (b * e) := by
    obtain ⟨u,v,rfl,rfl,h⟩ := h
    obtain ⟨w,z,rfl,rfl,k⟩ := k
    exact ⟨u*w, v*z, by ring, by ring, by simp only [map_mul, h, k]⟩

  have scaledProd {ι : Type} {s : Finset ι} {D A B : ι → R}
      (h : ∀ i ∈ s, Scaled (D i) (A i) (B i)) :
      Scaled (∏ i ∈ s, D i) (∏ i ∈ s, A i) (∏ i ∈ s, B i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [prod_empty] using same (a := 1) rfl
    | @insert i s hi ih =>
      simp only [prod_insert hi]
      exact multiply (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

  have scaledSum {d : R} {ι : Type} {s : Finset ι} {A B : ι → R}
      (h : ∀ i ∈ s, Scaled d (A i) (B i)) :
      Scaled d (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty]; exact zeroPair
    | @insert i s hi ih =>
      simp only [sum_insert hi]
      exact addition (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

  have scaled_binomial {x y c : R} (h : φ (y-x) = 0) (hc : 2 = (y-x)^2 * c) (i j : ℕ) :
      Scaled (y-x) (x^i*y^j + x^j*y^i) (x^i*y^j - x^j*y^i) := by
    obtain ⟨u,hu⟩ := sub_dvd_pow_sub_pow y x i
    obtain ⟨v,hv⟩ := sub_dvd_pow_sub_pow y x j
    let z := x^i*v - x^j*u
    have hz : x^i*y^j - x^j*y^i = (y-x) * z := by
      dsimp [z]
      linear_combination x^i * hv - x^j * hu
    refine ⟨z + (y-x)*c*(x^j*y^i), z, ?_, hz, by simp [h]⟩
    linear_combination hz + x^j*y^i * hc

  let A := vandermonde x
  let w (σ : Perm (Fin n)) : R := ((Perm.sign σ : ℤ) : R)
  have hw (σ : Perm (Fin n)) (i j : Fin n) (hne : i ≠ j) :
      w (σ * swap i j) = w σ * (-1) := by
    simp [w, Perm.sign_swap hne]
  have hperm : A.permanent = ∑ σ : Perm (Fin n), (1 : R) * ∏ i, A i (σ i) := by
    rw [← permanent_transpose]
    simp only [permanent, transpose_apply,one_mul]
  have hdet : A.det = ∑ σ : Perm (Fin n), w σ * ∏ i, A i (σ i) := by
    rw [← det_transpose,det_apply']
    rfl
  change Scaled (∏ e ∈ E, (x e.2 - x e.1)) A.permanent A.det
  rw [hperm,hdet,paired_sum A 1 (fun _ => 1) (by simp) E h,paired_sum A (-1) w hw E h]
  apply scaledSum
  intro σ _
  have hneg : (-1 : F) = 1 := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [one_add_one_eq_two, h2]
  have hw' : φ 1 = φ (w σ) := by
    rcases Int.units_eq_one_or (Perm.sign σ) with eq|eq <;> simp [w,eq,hneg]
  have hs := multiply (same hw') (same
    (a := ∏ i ∈ singleRows E, A i (σ i)) rfl)
  have hp : Scaled (∏ e ∈ E, (x e.2 - x e.1))
      (∏ e ∈ E, piece A 1 σ e) (∏ e ∈ E, piece A (-1) σ e) := by
    apply scaledProd
    intro e he
    obtain ⟨hr,c,hc'⟩ := hc e he
    simp only [piece,A,vandermonde_apply,one_mul,neg_mul,← sub_eq_add_neg]
    split
    · exact scaled_binomial hr hc' _ _
    · exact zeroPair
  simpa only [one_mul] using multiply hs hp

theorem permanent_of_pairs [IsDomain R] [IsDomain F] (h2 : (2 : F) = 0)
    (x : Fin n → R) (hx : Function.Injective x)
    (hsmall : ∀ i j k, i ≠ j → i ≠ k → φ (x i) = φ (x j) → φ (x i) = φ (x k) → j = k)
    (hd : ∀ i j, i ≠ j → φ (x i) = φ (x j) → ∃ c, 2 = (x j - x i)^2 * c) :
    (vandermonde x).permanent ≠ 0 := by
  classical
  let T := (univ : Finset (Fin n × Fin n)).filter fun e => e.1 < e.2
  let P (e : Fin n × Fin n) := φ (x e.1) = φ (x e.2)
  let E := T.filter P
  let D := ∏ e ∈ E, (x e.2 - x e.1)
  let U := ∏ e ∈ T.filter (fun e => ¬P e), (x e.2 - x e.1)
  have data (e : Fin n × Fin n) (he : e ∈ E) : e.1 < e.2 ∧ φ (x e.1) = φ (x e.2) :=
    ⟨(mem_filter.mp (mem_filter.mp he).1).2, (mem_filter.mp he).2⟩
  have matching : (∀ e ∈ E, e.1 < e.2) ∧ ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 := by
    refine ⟨fun e he => (data e he).1, ?_⟩
    rintro ⟨i,j⟩ he ⟨k,l⟩ hf h
    obtain ⟨a,b⟩ := data _ he
    obtain ⟨c,d⟩ := data _ hf
    simp only at a b c d ⊢
    refine ⟨?_,?_,?_,?_⟩
    · rintro rfl
      exact h (Prod.ext rfl (hsmall _ _ _ a.ne c.ne b d))
    · rintro rfl
      exact (ne_of_gt (c.trans a)) (hsmall _ _ _ a.ne c.ne' b d.symm)
    · rintro rfl
      exact (a.trans c).ne (hsmall _ _ _ a.ne' c.ne b.symm d)
    · rintro rfl
      exact h (Prod.ext (hsmall _ _ _ a.ne' c.ne' b.symm d.symm) rfl)
  have hs : ∃ u v : R, (vandermonde x).permanent = D * u ∧
      (vandermonde x).det = D * v ∧ φ u = φ v := by
    apply scaled_vandermonde h2 x E matching
    intro e he
    obtain ⟨lt,eq⟩ := data e he
    exact ⟨by rw [map_sub,eq,sub_self], hd _ _ lt.ne eq⟩
  have fac : (vandermonde x).det = D * U := by
    rw [det_product]
    exact (prod_filter_mul_prod_filter_not T P (fun e => x e.2 - x e.1)).symm
  have dn : D ≠ 0 := by
    intro z
    exact (det_vandermonde_ne_zero_iff.mpr hx) (by rw [fac,z,zero_mul])
  have un : φ U ≠ 0 := by
    dsimp [U]
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro e he
    rw [map_sub,sub_ne_zero]
    exact Ne.symm (mem_filter.mp he).2
  obtain ⟨u,v,hp,hv,eq⟩ := hs
  intro hz
  have vu : v = U := mul_left_cancel₀ dn (hv.symm.trans fac)
  have uz : u = 0 := (mul_eq_zero.mp (hp.symm.trans hz)).resolve_left dn
  exact un (by rw [← vu,← eq,uz,map_zero])

theorem eq_of_odd [IsDomain R] [IsDomain F] {m : ℕ} (hm : Odd m) (h2 : (2 : F) = 0)
    {x y : R} (hx : x^m = 1) (hy : y^m = 1) (he : φ x = φ y) : x = y := by
  have mp : m ≠ 0 := by have := Nat.odd_iff.mp hm; omega
  have yn : φ y ≠ 0 := by
    intro z
    have hh := congrArg φ hy
    rw [map_pow,z,zero_pow mp,map_one] at hh
    exact zero_ne_one hh
  have mc : (m : F) = 1 := by
    obtain ⟨k,rfl⟩ := hm
    simp [h2]
  by_contra h
  have hz := geom_sum₂_mul x y m
  rw [hx,hy,sub_self] at hz
  have hu := congrArg φ ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr h))
  rw [RingHom.map_geom_sum₂,he,geom_sum₂_self,mc,one_mul,map_zero] at hu
  exact pow_ne_zero _ yn hu

theorem unit_of_cycle {u : R} {m : ℕ} (h : 0 < m) (hu : u^m = 1) : IsUnit u := by
  apply isUnit_iff_dvd_one.mpr
  exact ⟨u^(m-1), by rw [← pow_succ', Nat.sub_add_cancel h,hu]⟩

end

theorem integral_character (G : Type*) [CommGroup G] [Finite G] [IsCyclic G] :
    ∃ f : G →* integralClosure ℤ (AlgebraicClosure ℚ), Function.Injective f := by
  let K := AlgebraicClosure ℚ
  let V := rootsOfUnity (Nat.card G) K
  let e : G ≃* V :=
    mulEquivOfCyclicCardEq (HasEnoughRootsOfUnity.natCard_rootsOfUnity K (Nat.card G)).symm
  let f := (Units.coeHom K).comp (V.subtype.comp e.toMonoidHom)
  have hf (g : G) : f g ∈ integralClosure ℤ K := by
    apply IsIntegral.of_pow (Nat.card_pos (α := G))
    rw [← map_pow, pow_card_eq_one', map_one]
    exact isIntegral_one
  refine ⟨f.codRestrict (integralClosure ℤ K) hf, ?_⟩
  intro a b h
  exact e.injective (Subtype.ext (Units.ext (congrArg Subtype.val h)))

theorem prime_two (R : Type*) [CommRing R] [IsDomain R] [CharZero R] [Algebra.IsIntegral ℤ R] :
    ∃ Q : Ideal R, Q.IsPrime ∧ (2 : R ⧸ Q) = 0 := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have : P.IsPrime := by
    apply (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
    exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_two
  have hk : RingHom.ker (algebraMap ℤ R) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ R)
  obtain ⟨Q,hq,eq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := R)
    P (by rw [hk]; exact bot_le)
  refine ⟨Q,hq,?_⟩
  have hc : (2 : ℤ) ∈ Ideal.comap (algebraMap ℤ R) Q := by
    rw [eq]
    exact Ideal.mem_span_singleton_self _
  have ht : (2 : R) ∈ Q := by
    change algebraMap ℤ R 2 ∈ Q at hc
    simpa using hc
  simpa only [← one_add_one_eq_two, map_add, map_one] using Ideal.Quotient.eq_zero_iff_mem.mpr ht

theorem character_with_zero (K : Type*) [CommGroupWithZero K] [Finite K] [IsCyclic Kˣ] :
    ∃ f : K →* integralClosure ℤ (AlgebraicClosure ℚ), Function.Injective f := by
  classical
  obtain ⟨g,hg⟩ := integral_character Kˣ
  let h := WithZero.lift' g
  have hn (x : Kˣ) : g x ≠ 0 := ((Group.isUnit x).map g).ne_zero
  have hi : Function.Injective h := by
    intro x y
    induction x <;> induction y <;> simp [h,hn,Ne.symm (hn _),hg.eq_iff]
  let e : K ≃* WithZero Kˣ := WithZero.withZeroUnitsEquiv.symm
  exact ⟨h.toMonoidHom.comp e.toMonoidHom, hi.comp e.injective⟩

section

variable {R F : Type*} [CommRing R] [CommRing F] [IsDomain R] [IsDomain F]
    {n : ℕ}

theorem power_pair {x y : R} {a : ℕ} (h : x ^ (2^a) = y ^ (2^a)) (h2 : x^2 ≠ y^2) :
    ∃ k : ℕ, (x^k)^2 + (y^k)^2 = 0 := by
  induction a with
  | zero =>
    simp only [pow_zero,pow_one] at h
    exact (h2 (congrArg (·^2) h)).elim
  | succ a ih =>
    rw [pow_succ,pow_mul,pow_mul] at h
    by_cases ha : x^(2^a) = y^(2^a)
    · exact ih ha
    have hsum := eq_neg_iff_add_eq_zero.mp ((sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left ha)
    cases a with
    | zero =>
      simp only [pow_zero,pow_one] at h
      exact (h2 h).elim
    | succ a =>
      rw [pow_succ,pow_mul,pow_mul] at hsum
      exact ⟨2^a,hsum⟩

theorem square_divides_two {x y : R} {a : ℕ} (h : x ^ (2^a) = y ^ (2^a)) (h2 : x^2 ≠ y^2)
    (hx : IsUnit x) (hy : IsUnit y) : ∃ c, 2 = (y-x)^2 * c := by
  obtain ⟨k,hk⟩ := power_pair h h2
  obtain ⟨c,hc⟩ := ((hx.pow k).mul (hy.pow k)).dvd (a := 1)
  have hh : 2 = (y^k-x^k)^2 * (-c) := by
    linear_combination 2 * hc + c * hk
  obtain ⟨z,hz⟩ := sub_dvd_pow_sub_pow y x k
  exact ⟨z^2 * (-c), by rw [hh,hz,mul_pow,mul_assoc]⟩

theorem permanent_two_per_class (φ : R →+* F) (h2 : (2 : F) = 0)
    {a m : ℕ} (hm : Odd m) (x : Fin n → R) (hx : ∀ i, x i ^ (2^a*m) = 1)
    (hs : Function.Injective (fun i => (x i)^2))
    (hc : ∀ i j k, i ≠ j → i ≠ k → (x i)^(2^a) = (x j)^(2^a) →
      (x i)^(2^a) = (x k)^(2^a) → j = k) : (vandermonde x).permanent ≠ 0 := by
  have hm' : 0 < m := by have := Nat.odd_iff.mp hm; omega
  have hu (i : Fin n) : IsUnit (x i) :=
    unit_of_cycle (Nat.mul_pos (pow_pos (by decide) _) hm') (hx i)
  have he (i j : Fin n) (eq : φ (x i) = φ (x j)) : (x i)^(2^a) = (x j)^(2^a) := by
    have hw (k : Fin n) : ((x k)^(2^a))^m = 1 := by rw [← pow_mul,hx]
    exact eq_of_odd hm h2 (φ := φ) (hw i) (hw j) (by rw [map_pow,map_pow,eq])
  apply permanent_of_pairs (φ := φ) h2 x (fun _ _ e => hs (congrArg (· ^ 2) e))
  · exact fun i j k ij ik hj hk => hc i j k ij ik (he i j hj) (he i k hk)
  · exact fun i j ij eq => square_divides_two (he i j eq) (hs.ne ij) (hu i) (hu j)

theorem prime_two_per_class {p a m : ℕ} [Fact p.Prime]
    (hp : p-1 = 2^a*m) (hm : Odd m) (x y : Fin n → ZMod p)
    (hx : ∀ i, x i ≠ 0) (hs : Function.Injective (fun i => (x i)^2))
    (hc : ∀ i j k, i ≠ j → i ≠ k → (x i)^(2^a) = (x j)^(2^a) →
      (x i)^(2^a) = (x k)^(2^a) → j = k) (hy : Function.Injective y) :
    ∃ σ : Perm (Fin n), Function.Injective fun i => y (σ i) * x i := by
  obtain ⟨f,hf⟩ := character_with_zero (ZMod p)
  obtain ⟨Q,hQ,h2⟩ := @prime_two (integralClosure ℤ (AlgebraicClosure ℚ)) _ _ _
    (by exact (inferInstance : Algebra.IsIntegral ℤ (integralClosure ℤ (AlgebraicClosure ℚ))))
  have hu (i : Fin n) : (f (x i))^(2^a*m) = 1 := by
    have he : (Units.mk0 (x i) (hx i)) ^ Nat.card (ZMod p)ˣ = 1 := pow_card_eq_one'
    rw [Nat.card_eq_fintype_card,ZMod.card_units,hp] at he
    have h : x i ^ (2^a*m) = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
        congrArg (Units.val : (ZMod p)ˣ → ZMod p) he
    rw [← map_pow,h,map_one]
  have lift (i j : Fin n) (l : ℕ) (e : f (x i)^l = f (x j)^l) : x i^l = x j^l := by
    rw [← map_pow,← map_pow] at e
    exact hf e
  have per := permanent_two_per_class (Ideal.Quotient.mk Q) h2 hm (f ∘ x) hu
    (fun i j e => hs (lift i j 2 e))
    (fun i j k ij ik hj hk => hc i j k ij ik (lift i j _ hj) (lift i k _ hk))
  obtain ⟨σ,hσ⟩ :=
    OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1_H1_R1.permanent_distinct_products _ (f ∘ y) per (hf.comp hy)
  refine ⟨σ,fun i j e => hσ ?_⟩
  simpa only [Function.comp_apply, ← map_mul] using congrArg f e

end

section

variable {m : ℕ} [Fact m.Prime]

/-- Only the transition into zero is allowed to retain the same bit. -/
theorem walk_bits {h : ZMod m} (hh : h ≠ 0) :
    ∃ w : ZMod m → ZMod 2, ∀ x, x ≠ 0 → w (x-h) ≠ w x := by
  refine ⟨fun x => ((x/h).val : ZMod 2),?_⟩
  intro x hx
  have hpos : 1 ≤ (x/h).val := ZMod.val_pos.mpr (div_ne_zero hx hh)
  have hn : Fact (1 < m) := ⟨(Fact.out : m.Prime).one_lt⟩
  have hd : ((x-h)/h).val + 1 = (x/h).val := by
    rw [sub_div, div_self hh,ZMod.val_sub (by rw [ZMod.val_one]; exact hpos)]
    rw [ZMod.val_one,Nat.sub_add_cancel hpos]
  intro eq
  have e := congrArg (fun i : ℕ => (i : ZMod 2)) hd
  simp only [Nat.cast_add,Nat.cast_one] at e
  dsimp only at eq
  rw [eq] at e
  exact one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))

theorem lift_permutation (h : ZMod m) (h2 : (2 : ZMod m) ≠ 0)
    (u v : ZMod m → ZMod 2) (hu : u 0 = 0) (hv : v 0 = 0)
    (separate : ∀ x, x ≠ 0 → u x + v x ≠ u (x-h) + v (x+h)) :
    ∃ f : Perm (ZMod m × ZMod 2), f 0 = 0 ∧
      Set.InjOn (fun z => z + f z) {z | z ≠ 0} ∧
      ∀ z, f z =
        let t := z.2 - u z.1
        let y := if t = 0 then z.1 else z.1 + 2*h
        (y,v y - t) := by
  let t (z : ZMod m × ZMod 2) := z.2 - u z.1
  let y (z : ZMod m × ZMod 2) := if t z = 0 then z.1 else z.1 + 2*h
  let g (z : ZMod m × ZMod 2) := (y z,v (y z) - t z)
  have recover (z z' : ZMod m × ZMod 2) (hx : z.1 = z'.1) (ht : t z = t z') : z = z' := by
    dsimp [t] at ht
    rw [hx] at ht
    exact Prod.ext hx (sub_left_injective ht)
  have gi : Function.Injective g := by
    intro z z' eq
    have he : y z = y z' := congrArg Prod.fst eq
    have hh : v (y z) - t z = v (y z') - t z' := congrArg Prod.snd eq
    rw [he] at hh
    have ht : t z = t z' := sub_right_injective hh
    apply recover z z' _ ht
    dsimp [y] at he
    rw [ht] at he
    split at he
    · exact he
    · exact add_right_cancel he
  have h0 : t 0 = 0 := by simp [t,hu]
  have hgo : g 0 = 0 := by simp [g,y,h0,hv]
  have color (z : ZMod m × ZMod 2) : z + g z = (z.1+y z,u z.1+v (y z)) := by
    refine Prod.ext ?_ ?_
    · rfl
    change z.2 + (v (y z) - (z.2 - u z.1)) = u z.1 + v (y z)
    ring
  have cross (z z' : ZMod m × ZMod 2) (hz : z ≠ 0)
      (ht : t z = 0) (ht' : t z' ≠ 0) (eq : z + g z = z' + g z') : False := by
    rw [color,color] at eq
    simp only [y,ht,ht', if_true,if_false,Prod.mk.injEq] at eq
    have e : z.1 = z'.1 + h := by
      apply mul_left_cancel₀ h2
      linear_combination eq.1
    have a : z.1 ≠ 0 := fun z0 => hz (recover z 0 z0 (ht.trans h0.symm))
    apply separate _ a
    rw [e,add_sub_cancel_right,show z'.1 + h + h = z'.1 + 2*h by ring]
    rw [e] at eq
    exact eq.2
  refine ⟨Equiv.ofBijective g ((Finite.injective_iff_bijective).mp gi),hgo,?_,fun _ => rfl⟩
  intro z hz z' hz' eq
  change z + g z = z' + g z' at eq
  by_cases ht : t z = 0
  · by_cases ht' : t z' = 0
    · rw [color,color] at eq
      have he := congrArg Prod.fst eq
      simp only [y,ht,ht',if_true,← two_mul] at he
      exact recover _ _ (mul_left_cancel₀ h2 he) (ht.trans ht'.symm)
    · exact (cross _ _ hz ht ht' eq).elim
  by_cases ht' : t z' = 0
  · exact (cross _ _ hz' ht' ht eq.symm).elim
  have nb : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b := by decide
  apply recover z z' _ (nb _ _ ht ht')
  rw [color,color] at eq
  have he := congrArg Prod.fst eq
  simp only [y,ht,ht',if_false] at he
  apply mul_left_cancel₀ h2
  linear_combination he

theorem prescribe (hm : 5 ≤ m) (r c : ZMod m × ZMod 2) (hr : r.1 ≠ 0) (hc : c ≠ 0)
    (hs : r.1 + c.1 ≠ 0) :
    ∃ f : Perm (ZMod m × ZMod 2), f 0 = 0 ∧ f r = c ∧
      Set.InjOn (fun z => z + f z) {z | z ≠ 0} := by
  have h2 : (2 : ZMod m) ≠ 0 := by
    have he := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (show 2 < m by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 m).mp he
  have h3 : (3 : ZMod m) ≠ 0 := by
    have he := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (show 3 < m by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 3 m).mp he
  obtain ⟨h,δ,hh,hy,hb,ha,hc0,hc1⟩ : ∃ (h : ZMod m) (δ : ZMod 2),
      h ≠ 0 ∧ (if δ = 0 then r.1 else r.1 + 2*h) = c.1 ∧
      -h ≠ r.1 ∧ c.1 - h ≠ 0 ∧ c.1 - h ≠ r.1 ∧
      (c.1 = 0 → c.2+δ = 0) := by
    by_cases eq : r.1 = c.1
    · refine ⟨2*r.1,0,mul_ne_zero h2 hr,by simpa using eq,?_,?_,?_,?_⟩
      · intro e
        apply mul_ne_zero h3 hr
        linear_combination -e
      · rw [← eq]
        intro e
        apply hr
        linear_combination -e
      · rw [← eq]
        intro e
        apply mul_ne_zero h2 hr
        linear_combination -e
      · exact fun z => (hr (eq.trans z)).elim
    · let d := (c.1-r.1)/2
      have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm eq)) h2
      have h : 2*d = c.1-r.1 := mul_div_cancel₀ _ h2
      have zero_bit (z : c.1 = 0) : c.2 ≠ 0 := fun w => hc (Prod.ext z w)
      let b := if c.1 = 0 then -c.2 else 1
      have bn : b ≠ 0 := by
        dsimp [b]
        split
        · exact neg_ne_zero.mpr (zero_bit ‹_›)
        · exact one_ne_zero
      refine ⟨d,b,hd,by rw [if_neg bn,h]; ring,?_,?_,?_,?_⟩
      · intro e
        apply hs
        linear_combination -h - 2 * e
      · intro e
        apply hs
        linear_combination h + 2 * e
      · intro e
        apply hd
        linear_combination h + e
      · intro z
        simp only [b,z,if_true,add_neg_cancel]
  obtain ⟨w,hw⟩ := walk_bits hh
  let u (i : ZMod m) :=
    if i = 0 then 0 else if i = r.1 then r.2 - δ else
    if i = -h then w i else c.2 + δ + w i
  let v (i : ZMod m) := u (i-h) - w (i-h)
  have hu : u 0 = 0 := by simp [u]
  have hv : v 0 = 0 := by simp [v,u,hh,hb]
  have hvr : v c.1 = c.2 + δ := by
    by_cases cy : c.1 = 0
    · rw [cy,hv,hc1 cy]
    simp [v,u,cy,ha,hc0]
  have sep (i : ZMod m) (hi : i ≠ 0) : u i + v i ≠ u (i-h) + v (i+h) := by
    dsimp [v]
    rw [add_sub_cancel_right]
    intro eq
    exact hw i hi (by linear_combination -eq)
  obtain ⟨f,hf,hinj,hform⟩ := lift_permutation h h2 u v hu hv sep
  refine ⟨f,hf,?_,hinj⟩
  have he : r.2 - u r.1 = δ := by simp [u,hr]
  rw [hform]
  simp only [he,hy,hvr,add_sub_cancel_right,Prod.mk.eta]

/-- Both omitted pairs may be antipodal. Keep the entire zero fibre fixed.
On the other fibres the two column slopes 1 and -3 give opposite sum slopes. -/
theorem fix_fibre (hm : 5 ≤ m) :
    ∃ f : Perm (ZMod m × ZMod 2), (∀ b, f (0,b) = (0,b)) ∧
      Set.InjOn (fun z => z + f z) {z | z ≠ 0} := by
  have h2 : (2 : ZMod m) ≠ 0 := by
    have he := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (show 2 < m by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 m).mp he
  have h3 : (3 : ZMod m) ≠ 0 := by
    have he := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (show 3 < m by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 3 m).mp he
  let w (i : ZMod m) : ZMod 2 := if i.val ≤ (-i).val then 0 else 1
  have different (i : ZMod m) (hi : i ≠ 0) : w i ≠ w (-i) := by
    have neq : i.val ≠ (-i).val := by
      intro e
      apply mul_ne_zero h2 hi
      have k := ZMod.val_injective _ e
      linear_combination k
    rcases lt_or_gt_of_ne neq with a|a
    · simp [w,a.le,a.not_ge]
    · simp [w,a.le,a.not_ge]
  let t (z : ZMod m × ZMod 2) := z.2 + w z.1
  let s (z : ZMod m × ZMod 2) := if t z = 0 then z.1 else -3*z.1
  let g (z : ZMod m × ZMod 2) := (s z,t z)
  have recover (z z' : ZMod m × ZMod 2) (h : z.1 = z'.1) (e : t z = t z') : z = z' := by
    dsimp [t] at e
    rw [h] at e
    exact Prod.ext h (add_right_cancel e)
  have hg : Function.Injective g := by
    intro z z' e
    have h : t z = t z' := congrArg Prod.snd e
    have f : s z = s z' := congrArg Prod.fst e
    apply recover z z' _ h
    dsimp only [s] at f
    rw [h] at f
    split at f
    · exact f
    · exact mul_left_cancel₀ (neg_ne_zero.mpr h3) f
  have opposite (z z' : ZMod m × ZMod 2) (hz : z ≠ 0)
      (ht : t z = 0) (ht' : t z' ≠ 0) (e : z + g z = z' + g z') : False := by
    have f : z.1 + s z = z'.1 + s z' := congrArg Prod.fst e
    simp only [s,ht,ht',if_true,if_false] at f
    have neg : z'.1 = -z.1 := by
      apply mul_left_cancel₀ h2
      linear_combination f
    have n : z.1 ≠ 0 := fun h => hz (recover z 0 h (ht.trans (by simp [t,w])))
    apply different _ n
    have c : z.2 + (z.2 + w z.1) = z'.2 + (z'.2 + w z'.1) := congrArg Prod.snd e
    simpa only [← add_assoc,CharTwo.add_self_eq_zero,zero_add,neg] using c
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg),?_,?_⟩
  · intro b
    change g (0,b) = (0,b)
    simp [g,s,t,w]
  intro z hz z' hz' e
  change z + g z = z' + g z' at e
  have f : z.1 + s z = z'.1 + s z' := congrArg Prod.fst e
  by_cases ht : t z = 0
  · by_cases ht' : t z' = 0
    · simp only [s,ht,ht',if_true,← two_mul] at f
      exact recover z z' (mul_left_cancel₀ h2 f) (ht.trans ht'.symm)
    · exact (opposite _ _ hz ht ht' e).elim
  by_cases ht' : t z' = 0
  · exact (opposite _ _ hz' ht' ht e.symm).elim
  have nb : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b := by decide
  apply recover z z' _ (nb _ _ ht ht')
  simp only [s,ht,ht',if_false] at f
  apply mul_left_cancel₀ h2
  linear_combination -f

theorem any_prescribed (hm : 5 ≤ m) (r c : ZMod m × ZMod 2)
    (hr : r ≠ 0) (hc : c ≠ 0) (hs : r.1 ≠ 0 → r.1 + c.1 ≠ 0) :
    ∃ f : Perm (ZMod m × ZMod 2), f 0 = 0 ∧ f r = c ∧
      Set.InjOn (fun z => z + f z) {z | z ≠ 0} := by
  by_cases a : r.1 = 0
  · by_cases b : c.1 = 0
    · obtain ⟨f,hf,hi⟩ := fix_fibre (m := m) hm
      have uniq : ∀ i j : ZMod 2, i ≠ 0 → j ≠ 0 → i = j := by decide
      have e : r = c := Prod.ext (a.trans b.symm) (uniq _ _
        (fun h => hr (Prod.ext a h)) (fun h => hc (Prod.ext b h)))
      exact ⟨f,hf 0,by rw [← e, show r = (0,r.2) from Prod.ext a rfl]; exact hf _,hi⟩
    obtain ⟨f,h0,h1,hi⟩ := prescribe hm c r b hr (by simp [a,b])
    refine ⟨f.symm,f.symm_apply_eq.mpr h0.symm,f.symm_apply_eq.mpr h1.symm,?_⟩
    intro i h j k e
    have nz (x) (hx : x ≠ 0) : f.symm x ≠ 0 := by
      intro eq
      exact hx ((f.symm_apply_eq.mp eq).trans h0)
    apply f.symm.injective
    apply hi (nz i h) (nz j k)
    simpa only [f.apply_symm_apply,add_comm] using e
  exact prescribe hm r c a hc (hs a)

variable {n : ℕ}

/-- Match any two lists omitting two entries each in the product group. -/
theorem all_deleted (hm : 5 ≤ m) (hc : n+2 = 2*m)
    (x y : Fin n → ZMod m × ZMod 2) (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ σ : Perm (Fin n), Function.Injective fun i => x i + y (σ i) := by
  classical
  have cardX : (univ \ univ.image x).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ hx]
    rw [card_univ,card_univ,Fintype.card_prod,Fintype.card_fin,ZMod.card,ZMod.card]
    omega
  obtain ⟨a,b,hab,E⟩ := card_eq_two.mp cardX
  have misses (z : ZMod m × ZMod 2) (hz : z ∈ ({a,b} : Finset _)) (i : Fin n) : x i ≠ z := by
    rw [← E] at hz
    exact fun e => (mem_sdiff.mp hz).2 (mem_image.mpr ⟨i,mem_univ _,e⟩)
  have ha := misses a (by simp)
  have hb := misses b (by simp)
  let M := univ \ univ.image y
  have card : M.card = 2 := by
    unfold M
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ hy]
    rw [card_univ,card_univ,Fintype.card_prod,Fintype.card_fin,ZMod.card,ZMod.card]
    omega
  let r := b - a
  have h2 : (2 : ZMod m) ≠ 0 := by
    have e := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (show 2 < m by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 m).mp e
  obtain ⟨u,v,huv,hM,hs⟩ : ∃ u v, u ≠ v ∧ M = {u,v} ∧ (r.1 ≠ 0 → r.1 + (v-u).1 ≠ 0) := by
    obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp card
    by_cases h : r.1 + (v-u).1 = 0
    · refine ⟨v,u,uv.symm,eq.trans (pair_comm ..),?_⟩
      intro hr h'
      apply mul_ne_zero h2 (show r.1 ≠ 0 from hr)
      change r.1 + (v.1-u.1) = 0 at h
      change r.1 + (u.1-v.1) = 0 at h'
      linear_combination h + h'
    · exact ⟨u,v,uv,eq,fun _ => h⟩
  obtain ⟨f,h0,hrc,hf⟩ :=
    any_prescribed hm r (v-u) (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr huv.symm) hs
  have place (i : Fin n) : ∃ j, y j = f (x i-a) + u := by
    have outside : f (x i-a) + u ∉ M := by
      rw [hM,mem_insert,mem_singleton]
      rintro (e|e)
      · have z := f.injective ((add_right_cancel (e.trans (zero_add u).symm)).trans h0.symm)
        exact ha i (sub_eq_zero.mp z)
      · have z := f.injective ((eq_sub_iff_add_eq.mpr e).trans hrc.symm)
        exact hb i (sub_left_injective z)
    have hin : f (x i-a) + u ∈ univ.image y :=
      Classical.byContradiction fun h => outside (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    obtain ⟨j,_,e⟩ := mem_image.mp hin
    exact ⟨j,e⟩
  choose s hs using place
  have inj : Function.Injective s := by
    intro i j e
    have eq := (hs i).symm.trans ((congrArg y e).trans (hs j))
    exact hx (sub_left_injective (f.injective (add_right_cancel eq)))
  refine ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp inj), ?_⟩
  intro i j e
  change x i + y (s i) = x j + y (s j) at e
  rw [hs,hs] at e
  apply hx
  have c : x i - a + f (x i - a) = x j - a + f (x j - a) := by
    apply Prod.ext
    · have q := congrArg Prod.fst e
      simp only [Prod.fst_add,Prod.fst_sub] at q ⊢
      linear_combination q
    · have q := congrArg Prod.snd e
      simp only [Prod.snd_add,Prod.snd_sub] at q ⊢
      linear_combination q
  exact sub_left_injective (hf (sub_ne_zero.mpr (ha i)) (sub_ne_zero.mpr (ha j)) c)

/-- Two deletions from each side of the multiplication table of a cyclic
group of order twice a prime at least five always leave a transversal. -/
theorem cyclic_deleted {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    (hm : 5 ≤ m) (hc : n+2 = 2*m) (hG : Nat.card G = 2*m)
    (x y : Fin n → G) (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ σ : Perm (Fin n), Function.Injective fun i => y (σ i) * x i := by
  have hc' : m.Coprime 2 :=
    (Nat.coprime_primes (Fact.out : m.Prime) Nat.prime_two).mpr (by omega)
  have : IsAddCyclic (ZMod m × ZMod 2) := by
    apply AddGroup.isAddCyclic_prod_iff.mpr
    refine ⟨inferInstance,inferInstance,?_⟩
    simpa only [Nat.card_eq_fintype_card,ZMod.card] using hc'
  let e : G ≃* Multiplicative (ZMod m × ZMod 2) :=
    mulEquivOfCyclicCardEq (by
      rw [hG,Nat.card_eq_fintype_card,Fintype.card_multiplicative,Fintype.card_prod,
        ZMod.card,ZMod.card,mul_comm])
  let L (z : G) := (e z).toAdd
  have hi : Function.Injective L := fun _ _ eq => e.injective (congrArg Multiplicative.ofAdd eq)
  obtain ⟨σ,hσ⟩ := all_deleted hm hc (L ∘ x) (L ∘ y) (hi.comp hx) (hi.comp hy)
  refine ⟨σ, fun i j eq => hσ ?_⟩
  have hw := congrArg e eq
  dsimp only at hw
  rw [mul_comm (y (σ i)),mul_comm (y (σ j)),map_mul,map_mul] at hw
  exact congrArg Multiplicative.toAdd hw

theorem prime_deleted {p : ℕ} [Fact p.Prime] (hm : 5 ≤ m) (hc : n+2 = 2*m) (hp : p-1 = 2*m)
    (x y : Fin n → ZMod p) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (ix : Function.Injective x) (iy : Function.Injective y) :
    ∃ σ : Perm (Fin n), Function.Injective fun i => y (σ i) * x i := by
  let X (i : Fin n) := Units.mk0 (x i) (hx i)
  let Y (i : Fin n) := Units.mk0 (y i) (hy i)
  have h : Nat.card (ZMod p)ˣ = 2*m := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units,hp]
  obtain ⟨σ,hσ⟩ := cyclic_deleted hm hc h X Y
    (fun _ _ e => ix (congrArg Units.val e)) (fun _ _ e => iy (congrArg Units.val e))
  exact ⟨σ,fun _ _ e => hσ (Units.ext e)⟩

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/reductions/arxiv-1811.10503.R2.H2.R1.H1.R1.H1.R1.lean#L31-L65 (via LTS Wiki)
-- The same reindexing works with any multiplicative character in each column.
theorem character_obstruction {K G : Type*} [CommRing K] [CommMonoid G] {n : ℕ}
    (a b : Fin n → G) (h : ¬∃ σ : Perm (Fin n), Function.Injective fun i => b (σ i) * a i)
    (χ : Fin n → G →* K) :
    (Matrix.of fun i j => χ j (b i)).det * (Matrix.of fun i j => χ j (a i)).permanent = 0 := by
  classical
  let A (π : Perm (Fin n)) : K := ∏ i : Fin n, χ i (a (π i))
  let B (τ : Perm (Fin n)) : K :=
    ((Perm.sign τ : ℤ) : K) * ∏ i : Fin n, χ i (b (τ i))
  have hx (π : Perm (Fin n)) : (∑ τ : Perm (Fin n), B τ * A (π * τ)) = 0 := by
    let M := Matrix.of fun i j : Fin n => χ j (b i * a (π i))
    have hid : M.det = ∑ τ : Perm (Fin n), B τ * A (π * τ) := by
      simp only [M, Matrix.det_apply', Matrix.of_apply, map_mul, Finset.prod_mul_distrib,
        A, B, Perm.mul_apply, mul_assoc]
    rw [← hid]
    have hbad : ¬Function.Injective fun i => b i * a (π i) := by
      intro hi
      apply h
      refine ⟨π.symm, fun i j eq => π.symm.injective (hi ?_)⟩
      simpa using eq
    unfold Function.Injective at hbad
    push Not at hbad
    obtain ⟨i,j,eq,hne⟩ := hbad
    apply Matrix.det_zero_of_row_eq hne
    funext l
    simp only [M,Matrix.of_apply,eq]
  rw [show (Matrix.of fun i j => χ j (b i)).det = ∑ τ : Perm (Fin n), B τ by
    simp only [Matrix.det_apply',Matrix.of_apply,B]]
  change (∑ τ : Perm (Fin n), B τ) * (∑ π : Perm (Fin n), A π) = 0
  rw [sum_mul]
  have hr (τ : Perm (Fin n)) : B τ * (∑ π : Perm (Fin n), A π) =
      ∑ π : Perm (Fin n), B τ * A (π * τ) := by
    rw [← mul_sum]
    exact congrArg (B τ * ·) ((Group.mulRight_bijective τ).sum_comp A).symm
  simp_rw [hr]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun π _ => hx π)

theorem flip_match {K : Type*} [CommMonoid K] {n : ℕ} {a b : Fin n → K}
    (h : ∃ σ : Perm (Fin n), Function.Injective fun i => a (σ i) * b i) :
    ∃ σ : Perm (Fin n), Function.Injective fun i => b (σ i) * a i := by
  obtain ⟨σ,hσ⟩ := h
  refine ⟨σ.symm, fun i j eq => σ.symm.injective (hσ ?_)⟩
  simpa only [σ.apply_symm_apply, mul_comm] using eq

/-- The dense obstruction. -/
def H1 : Prop :=
  ∀ n p : ℕ, 17 ≤ n → p.Prime → n+3 ≤ p → p < 2*n →
    (p = n+3 → ¬ ((p-1)/2).Prime) →
    let a := fun i : Fin n => ((i.val+1 : ℕ) : ZMod p)
    ∀ b : Fin n → ZMod p, Function.Injective b → (∀ i, b i ≠ 0) → (∃ i, b i = 1) →
    (∀ i, ∃ j, j ≠ i ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b i * (n : ZMod p) = b j * (k : ZMod p)) →
    (∀ d : ℕ, 0 < d → (p-1).Coprime d → (vandermonde (fun i => a i ^ d)).permanent = 0) →
    (∀ (K : Type) [CommRing K] (χ : Fin n → ZMod p →* K),
      let X := Matrix.of fun i j => χ j (a i)
      let Y := Matrix.of fun i j => χ j (b i)
      X.det * Y.permanent = 0 ∧ Y.det * X.permanent = 0) →
    ∃ σ : Equiv.Perm (Fin n), Function.Injective fun i => b (σ i) * a i

/-- Below the halfway point both lists must fail the coset test. -/
def H2 : Prop :=
  ∀ n p : ℕ, 17 ≤ n → p.Prime → 2*n < p → p < n^2 →
    ∀ q m : ℕ, 3 ≤ q → Odd m → p-1 = 2^q*m →
    let a := fun i : Fin n => ((i.val+1 : ℕ) : ZMod p)
    ∀ b : Fin n → ZMod p, Function.Injective b → (∀ i, b i ≠ 0) → (∃ i, b i = 1) →
    (∀ i, ∃ j, j ≠ i ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b i * (n : ZMod p) = b j * (k : ZMod p)) →
    (∀ d : ℕ, 0 < d → (p-1).Coprime d → (vandermonde (fun i => a i ^ d)).permanent = 0) →
    (∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ a i^(2^q) = a j^(2^q) ∧ a i^(2^q) = a k^(2^q)) →
    (¬Function.Injective (fun i => b i ^ 2) ∨
      ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ b i^(2^q) = b j^(2^q) ∧ b i^(2^q) = b k^(2^q)) →
    (∀ (K : Type) [CommRing K] (χ : Fin n → ZMod p →* K),
      let X := Matrix.of fun i j => χ j (a i)
      let Y := Matrix.of fun i j => χ j (b i)
      X.det * Y.permanent = 0 ∧ Y.det * X.permanent = 0) →
    ∃ σ : Equiv.Perm (Fin n), Function.Injective fun i => b (σ i) * a i

theorem triple_required {p n q m : ℕ} [Fact p.Prime] (de : p-1 = 2^q*m)
    (hm : Odd m) (x y : Fin n → ZMod p)
    (hx : ∀ i, x i ≠ 0) (hs : Function.Injective (fun i => (x i)^2))
    (hy : Function.Injective y)
    (bad : ¬∃ σ : Perm (Fin n), Function.Injective fun i => y (σ i) * x i) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x i^(2^q) = x j^(2^q) ∧ x i^(2^q) = x k^(2^q) := by
  by_contra h
  apply bad
  apply prime_two_per_class de hm x y hx hs _ hy
  exact fun i j k ij ik a b => by
    by_contra jk
    exact h ⟨i,j,k,ij,ik,jk,a,b⟩

theorem large_two_part {K : Type*} [Field K] {n q : ℕ} (a : Fin n → K)
    (hs : Function.Injective (fun i => a i ^ 2))
    (ht : ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ a i^(2^q) = a j^(2^q) ∧ a i^(2^q) = a k^(2^q)) :
    3 ≤ q := by
  obtain ⟨i,j,k,ij,ik,jk,b,c⟩ := ht
  by_contra h
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hq with rfl|rfl|rfl
  · simp only [pow_zero,pow_one] at b
    exact ij (hs (congrArg (· ^ 2) b))
  · exact ij (hs b)
  · rw [show (2:ℕ)^2 = 2*2 by rfl,pow_mul,pow_mul] at b c
    have bj := (sq_eq_sq_iff_eq_or_eq_neg.mp b).resolve_left (hs.ne ij)
    have ck := (sq_eq_sq_iff_eq_or_eq_neg.mp c).resolve_left (hs.ne ik)
    exact jk (hs (neg_injective (bj.symm.trans ck)))

theorem main : H1 → H2 → OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro dense sparse n p hn _ hp hlow hup B hcard hzero hone hblock hvanish
  have : Fact p.Prime := ⟨hp⟩
  let a := fun i : Fin n => ((i.val+1 : ℕ) : ZMod p)
  let u : Fin n ≃ B := (Fintype.equivFinOfCardEq (show Fintype.card ↥B = n by
    simpa only [Fintype.card_coe] using hcard)).symm
  let b (i : Fin n) : ZMod p := (u i).val
  have hb : Function.Injective b := Subtype.val_injective.comp u.injective
  have hit (z : ZMod p) (hz : z ∈ B) : ∃ i, b i = z := by
    obtain ⟨i,hi⟩ := u.surjective ⟨z,hz⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  have b0 (i : Fin n) : b i ≠ 0 := fun z => hzero (z ▸ (show b i ∈ B from (u i).property))
  have block (i : Fin n) :
      ∃ j, j ≠ i ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b i * (n : ZMod p) = b j * (k : ZMod p) := by
    obtain ⟨s,hs,hi,hk⟩ := hblock (b i) (u i).property
    obtain ⟨j,rfl⟩ := hit s hs
    exact ⟨j,fun e => hi (congrArg b e),hk⟩
  suffices ∃ σ : Perm (Fin n), Function.Injective fun i => b (σ i) * a i by
    obtain ⟨σ,hσ⟩ := this
    refine ⟨fun i => b (σ i),hb.comp σ.injective,?_,hσ⟩
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact (u (σ i)).property
    · intro hz
      obtain ⟨i,rfl⟩ := hit z hz
      exact ⟨σ.symm i, by simp⟩
  by_contra bad
  have bad' : ¬∃ σ : Perm (Fin n), Function.Injective fun i => a (σ i) * b i :=
    fun h => bad (flip_match h)
  have obstruction (K : Type) [CommRing K] (χ : Fin n → ZMod p →* K) :
      let X := Matrix.of fun i j => χ j (a i)
      let Y := Matrix.of fun i j => χ j (b i)
      X.det * Y.permanent = 0 ∧ Y.det * X.permanent = 0 :=
    ⟨character_obstruction b a bad' χ,
     character_obstruction a b bad χ⟩
  have ha (i : Fin n) : a i ≠ 0 := by
    intro z
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      ((ZMod.natCast_eq_zero_iff (i.val+1) p).mp z)
  have ai : Function.Injective a := by
    intro i j h
    have hv := congrArg ZMod.val h
    dsimp [a] at hv
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  by_cases hl : p < 2*n
  · suffices hns : p = n+3 → ¬ ((p-1)/2).Prime from
      bad (dense n p hn hp hlow hl hns b hb b0 (hit 1 hone) block hvanish obstruction)
    intro he hm
    have : Fact ((p-1)/2).Prime := ⟨hm⟩
    exact bad (prime_deleted (m := (p-1)/2) (by omega) (by omega) (by omega) a b ha b0 ai hb)
  have hn' : 2*n < p := by omega
  have hs : Function.Injective (fun i => (a i)^2) := by
    intro i j eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · exact ai h
    · have hv : (((i.val+1)+(j.val+1) : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_add]
        exact eq_neg_iff_add_eq_zero.mp h
      exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        ((ZMod.natCast_eq_zero_iff _ _).mp hv)).elim
  obtain ⟨q,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (n := p-1) (by omega)
  have ht := triple_required he hm a b ha hs hb bad
  have hq := large_two_part a hs ht
  apply bad
  refine sparse n p hn hp hn' hup q m hq hm he b hb b0 (hit 1 hone) block hvanish ht ?_ obstruction
  by_cases hbs : Function.Injective (fun i => b i^2)
  · exact Or.inr (triple_required he hm b a b0 hbs ai bad')
  · exact Or.inl hbs

end OMA.R_arxiv_1811_10503_R2_H2_R1_H1_R1_H1_R1_H2_R1
