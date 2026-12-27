import OMAReductions.R_oeis_a338073_R1

-- Reduction oeis-a338073.R1.H2.R1 of step oeis-a338073.R1.H2
-- Credit: @winsid96

/-!
The step asks for arbitrarily late prime extensions even by already used
suffixes. It contains two questions.

H2 asks for a single opportunity for a missing prime p > 5, starting
when the last smaller prime above 5 in its residue class modulo three
has appeared (or at stage 1 if there are none). H1, proved below, says
that only this class can compete. Theorem permutation_iff proves that
H2 alone is equivalent to the original OEIS rank permutation.

H3 concerns later returns. Starting with a selection or a successful
repeat no larger than the actual choice, it asks for one later hit
with a strictly larger actual choice. Theorem converse proves both open
conditions necessary. Recurrence of 7 and 11 already implies that the
sequence never stalls, so the sibling hypothesis is automatic.
-/

namespace OMA.R_oeis_a338073_R1_H2_R1

open OMA.S_oeis_a338073

section

-- Credit: @survexman (the two identities below, with public names).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6163c4bbe824d62fe9994e343f4b6d7190223316/reductions/oeis-a338073.R1.lean#L11-L13 (via LTS Wiki)
lemma seqRev_succ' (n : ℕ) : seqRev (n + 1) =
    sInf {p : ℕ | Nat.Prime p ∧ p ∉ seqRev n ∧
      Nat.Prime (concat10 (concatList (seqRev n).reverse) p)} :: seqRev n := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6163c4bbe824d62fe9994e343f4b6d7190223316/reductions/oeis-a338073.R1.lean#L15-L18 (via LTS Wiki)
lemma a_succ' (n : ℕ) : a083758 (n + 1) =
    sInf {p : ℕ | Nat.Prime p ∧ p ∉ seqRev n ∧
      Nat.Prime (concat10 (concatList (seqRev n).reverse) p)} := by
  simp [a083758, seqRev_succ']

lemma cons_step (n : ℕ) :
    seqRev (n + 1) = a083758 (n + 1) :: seqRev n := by
  rw [seqRev_succ', a_succ']

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6163c4bbe824d62fe9994e343f4b6d7190223316/reductions/oeis-a083756.R1.lean#L102-L105 (via LTS Wiki)
lemma prefix_step (n : ℕ) : concatList (seqRev (n+1)).reverse =
    concat10 (concatList (seqRev n).reverse) (a083758 (n+1)) := by
  rw [cons_step]
  simp [concatList]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6163c4bbe824d62fe9994e343f4b6d7190223316/reductions/oeis-a083677.R1.lean#L38-L40 (via LTS Wiki)
lemma concat_mod_three (x y : ℕ) : concat10 x y ≡ x+y [MOD 3] := by
  have h : 10 ≡ 1 [MOD 3] := by decide
  simpa [concat10] using ((h.pow (Nat.digits 10 y).length).mul_left x).add_right y

lemma keep {i n p : ℕ} (hi : i ≤ n) (hp : p ∈ seqRev i) : p ∈ seqRev n := by
  induction n, hi using Nat.le_induction with
  | base => exact hp
  | succ n _ ih => rw [cons_step]; exact List.mem_cons_of_mem _ ih

lemma chosen {n p : ℕ} (hp : p.Prime) (hu : p ∉ seqRev n)
    (ht : (concat10 (concatList (seqRev n).reverse) p).Prime) :
    (a083758 (n+1)).Prime ∧ a083758 (n+1) ∉ seqRev n ∧
      (concat10 (concatList (seqRev n).reverse) (a083758 (n+1))).Prime ∧
      a083758 (n+1) ≤ p := by
  rw [a_succ']
  let S := {q : ℕ | q.Prime ∧ q ∉ seqRev n ∧
    (concat10 (concatList (seqRev n).reverse) q).Prime}
  have h : p ∈ S := ⟨hp, hu, ht⟩
  have h' := Nat.sInf_mem (show S.Nonempty from ⟨p, h⟩)
  exact ⟨h'.1, h'.2.1, h'.2.2, Nat.sInf_le h⟩

lemma start : seqRev 1 = [3, 2] := by
  have h := chosen (n := 0) (p := 3) (by decide)
    (by rw [seqRev]; decide) (by rw [seqRev]; decide)
  have h2 := h.1.two_le
  have h3 := h.2.2.2
  have hne : a083758 (0+1) ≠ 2 := by
    intro he
    apply h.2.1
    rw [he, seqRev]
    simp
  rw [show 1 = 0 + 1 by rfl, cons_step, show a083758 (0+1) = 3 by omega, seqRev]

lemma stopped {n : ℕ} (h : ¬ ∃ p : ℕ, p.Prime ∧ p ∉ seqRev n ∧
    (concat10 (concatList (seqRev n).reverse) p).Prime) :
    a083758 (n+1) = 0 ∧
      concatList (seqRev (n+1)).reverse = concatList (seqRev n).reverse := by
  have hz : a083758 (n+1) = 0 := by
    rw [a_succ', Set.not_nonempty_iff_eq_empty.mp
      (show ¬ {p : ℕ | p.Prime ∧ p ∉ seqRev n ∧
        (concat10 (concatList (seqRev n).reverse) p).Prime}.Nonempty from h),
      Nat.sInf_empty]
  refine ⟨hz, ?_⟩
  rw [prefix_step, hz]
  simp [concat10]

/-- Even a stalled prefix remains prime, since zero has an empty digit list. -/
lemma prefix_prime (n : ℕ) : (concatList (seqRev n).reverse).Prime := by
  induction n with
  | zero => rw [seqRev]; decide
  | succ n ih =>
    by_cases h : ∃ p : ℕ, p.Prime ∧ p ∉ seqRev n ∧
        (concat10 (concatList (seqRev n).reverse) p).Prime
    · obtain ⟨p, hp, hu, ht⟩ := h
      rw [prefix_step]
      exact (chosen hp hu ht).2.2.1
    · rwa [(stopped h).2]

lemma prefix_lower {n : ℕ} (hn : 1 ≤ n) :
    23 ≤ concatList (seqRev n).reverse := by
  induction n, hn using Nat.le_induction with
  | base => rw [start]; decide
  | succ n _ ih =>
    rw [prefix_step, concat10]
    exact ih.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_add_right _ _))

lemma prime_residue {p : ℕ} (hp : p.Prime) (h : 3 < p) : p % 3 ≠ 0 := by
  intro he
  rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he) with he' | he' <;> omega

lemma compatible {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (h : 5 < p)
    (ht : (concat10 (concatList (seqRev n).reverse) p).Prime) :
    p % 3 = concatList (seqRev n).reverse % 3 := by
  have hpre := prefix_lower hn
  have ha := prime_residue (prefix_prime n) (by omega)
  have hb := prime_residue hp (by omega)
  have hc := prime_residue ht (by unfold concat10; omega)
  have he : concat10 (concatList (seqRev n).reverse) p % 3 =
      (concatList (seqRev n).reverse + p) % 3 := concat_mod_three _ _
  omega

end

section

lemma large_fresh {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime)
    (hu : q ∉ seqRev n) (ht : (concat10 (concatList (seqRev n).reverse) q).Prime) :
    5 < q := by
  have hq2 := hq.two_le
  have h2 : q ≠ 2 := fun he => hu (keep hn (by rw [start, he]; simp))
  have h3 : q ≠ 3 := fun he => hu (keep hn (by rw [start, he]; simp))
  have h4 : q ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hq
  have h5 : q ≠ 5 := by
    intro he
    have hb := prefix_lower hn
    have hcon (x : ℕ) : concat10 x 5 = x * 10 + 5 := by simp [concat10]
    rw [he, hcon] at ht
    rcases ht.eq_one_or_self_of_dvd 5
      (show 5 ∣ concatList (seqRev n).reverse * 10 + 5 from
        ⟨concatList (seqRev n).reverse * 2 + 1, by omega⟩) with h | h <;> omega
  omega

/-- Only a smaller, still unused prime in the same residue class can
stop an admissible suffix from being selected at its first opportunity. -/
def H1 : Prop :=
  ∀ (n p : ℕ), 1 ≤ n → p.Prime → 5 < p → p ∉ seqRev n →
    (concat10 (concatList (seqRev n).reverse) p).Prime →
    (a083758 (n+1)).Prime ∧ 5 < a083758 (n+1) ∧ a083758 (n+1) ≤ p ∧
      a083758 (n+1) % 3 = p % 3 ∧ a083758 (n+1) ∉ seqRev n

theorem same_class : H1 := by
  intro n p hn hp hbig hu ht
  obtain ⟨hq, hqu, hqt, hle⟩ := chosen hp hu ht
  have hq' := large_fresh hn hq hqu hqt
  exact ⟨hq, hq', hle, (compatible hn hq hq' hqt).trans
    (compatible hn hp hbig ht).symm, hqu⟩

/-- A stall persists, including the exact set of prime terms already seen. -/
lemma frozen {n : ℕ} (h : ¬ ∃ p : ℕ, p.Prime ∧ p ∉ seqRev n ∧
    (concat10 (concatList (seqRev n).reverse) p).Prime)
    {m : ℕ} (hm : n ≤ m) :
    concatList (seqRev m).reverse = concatList (seqRev n).reverse ∧
    ∀ p : ℕ, p.Prime → (p ∈ seqRev m ↔ p ∈ seqRev n) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨rfl, fun _ _ => Iff.rfl⟩
  | succ m hnm ih =>
    have hs : ¬ ∃ p : ℕ, p.Prime ∧ p ∉ seqRev m ∧
        (concat10 (concatList (seqRev m).reverse) p).Prime := by
      rintro ⟨p, hp, hu, ht⟩
      rw [ih.1] at ht
      exact h ⟨p, hp, fun hm => hu (keep hnm hm), ht⟩
    obtain ⟨hz, he⟩ := stopped hs
    refine ⟨he.trans ih.1, fun p hp => ?_⟩
    rw [cons_step, hz, List.mem_cons, or_iff_right hp.ne_zero]
    exact ih.2 p hp

/-- Recurrence of just the two suffixes 7 and 11 rules out stalling.
They require opposite residues of the frozen prefix. -/
lemma live_of_pair
    (h7 : ∀ N : ℕ, ∃ n ≥ N, (concat10 (concatList (seqRev n).reverse) 7).Prime)
    (h11 : ∀ N : ℕ, ∃ n ≥ N, (concat10 (concatList (seqRev n).reverse) 11).Prime) :
    OMA.R_oeis_a338073_R1.H1 := by
  intro n
  by_contra h
  obtain ⟨i, hi, hi'⟩ := h7 (n + 1)
  obtain ⟨j, hj, hj'⟩ := h11 (n + 1)
  have ha := compatible (by omega : 1 ≤ i) (by decide : Nat.Prime 7) (by decide) hi'
  have hb := compatible (by omega : 1 ≤ j) (by decide : Nat.Prime 11) (by decide) hj'
  rw [(frozen h (by omega : n ≤ i)).1] at ha
  rw [(frozen h (by omega : n ≤ j)).1] at hb
  omega

lemma selected (h : OMA.R_oeis_a338073_R1.H1) (n : ℕ) :
    (a083758 (n+1)).Prime ∧ a083758 (n+1) ∉ seqRev n ∧
      (concat10 (concatList (seqRev n).reverse) (a083758 (n+1))).Prime := by
  rw [a_succ']
  exact Nat.sInf_mem (h n)

lemma schedule (h : OMA.R_oeis_a338073_R1.H1) {n : ℕ} (hn : 1 ≤ n) :
    concatList (seqRev n).reverse % 3 = n % 2 + 1 := by
  induction n, hn using Nat.le_induction with
  | base => rw [start]; decide
  | succ n hn ih =>
    obtain ⟨hq, hu, ht⟩ := selected h n
    have he := compatible hn hq (large_fresh hn hq hu ht) ht
    rw [prefix_step]
    have hm : concat10 (concatList (seqRev n).reverse) (a083758 (n+1)) % 3 =
        (concatList (seqRev n).reverse + a083758 (n+1)) % 3 := concat_mod_three _ _
    rw [hm, Nat.add_mod, he, ih, Nat.add_mod n 1 2]
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> rw [h]

lemma step_mem (n : ℕ) : a083758 (n+1) ∈ seqRev (n+1) := by
  rw [cons_step]; exact List.mem_cons_self

/-- Every bounded pool of candidates is eventually left behind. -/
lemma escapes (h : OMA.R_oeis_a338073_R1.H1) (p : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, p < a083758 (n+1) := by
  induction p with
  | zero => exact ⟨0, fun n _ => (selected h n).1.pos⟩
  | succ p ih =>
    obtain ⟨b, hb⟩ := ih
    by_cases he : ∃ i : ℕ, p+1 ∈ seqRev i
    · obtain ⟨i, hi⟩ := he
      refine ⟨max i b, fun n hn => ?_⟩
      have hne : a083758 (n+1) ≠ p+1 :=
        fun he => (selected h n).2.1 (he.symm ▸ keep (by omega : i ≤ n) hi)
      have := hb n (by omega)
      omega
    · refine ⟨b, fun n hn => ?_⟩
      have hne : a083758 (n+1) ≠ p+1 :=
        fun h' => he ⟨n+1, h' ▸ step_mem n⟩
      have := hb n hn
      omega

end

section

/-- At the first stage from 1 onwards with all smaller primes above 5
of the same residue already used, an absent p needs just one future hit. -/
def H2 : Prop :=
  ∀ (p n : ℕ), p.Prime → 5 < p → 1 ≤ n → p ∉ seqRev n →
    (∀ q : ℕ, q.Prime → 5 < q → q < p → q % 3 = p % 3 → q ∈ seqRev n) →
    (∀ i : ℕ, 1 ≤ i → i < n →
      ¬ ∀ q : ℕ, q.Prime → 5 < q → q < p → q % 3 = p % 3 → q ∈ seqRev i) →
    ∃ m ≥ n, (concat10 (concatList (seqRev m).reverse) p).Prime

lemma common_stage (p : ℕ)
    (h : ∀ q < p, q.Prime → 5 < q → ∃ i, q ∈ seqRev i) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ q < p, q.Prime → 5 < q → q ∈ seqRev n := by
  induction p with
  | zero => exact ⟨1, le_rfl, fun _ hq => by omega⟩
  | succ p ih =>
    obtain ⟨n, hn, hs⟩ := ih fun q hq => h q (by omega)
    by_cases hp : p.Prime ∧ 5 < p
    · obtain ⟨i, hi⟩ := h p (by omega) hp.1 hp.2
      refine ⟨max n i, by omega, fun q hq hpr hbig => ?_⟩
      by_cases he : q = p
      · subst q
        exact keep (le_max_right _ _) hi
      · exact keep (le_max_left _ _) (hs q (by omega) hpr hbig)
    · refine ⟨n, hn, fun q hq hpr hbig => hs q ?_ hpr hbig⟩
      have : q ≠ p := by rintro rfl; exact hp ⟨hpr, hbig⟩
      omega

theorem coverage (h₁ : H1) (h₂ : H2) :
    ∀ p : ℕ, p.Prime → 5 < p → ∃ i, p ∈ seqRev i := by
  classical
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hbig
    obtain ⟨b, hb, hb'⟩ := common_stage p ih
    let R (i : ℕ) := 1 ≤ i ∧
      ∀ q : ℕ, q.Prime → 5 < q → q < p → q % 3 = p % 3 → q ∈ seqRev i
    have hex : ∃ i, R i := ⟨b, hb, fun q hq hq' hqp _ => hb' q hqp hq hq'⟩
    let n := Nat.find hex
    have hn : R n := Nat.find_spec hex
    by_cases hu : p ∈ seqRev n
    · exact ⟨n, hu⟩
    obtain ⟨m, hnm, ht⟩ := h₂ p n hp hbig hn.1 hu hn.2
      (fun i hi hin hall => Nat.find_min hex hin ⟨hi, hall⟩)
    by_cases hv : p ∈ seqRev m
    · exact ⟨m, hv⟩
    obtain ⟨hq, hq', hqp, he, hqu⟩ := h₁ m p (hn.1.trans hnm) hp hbig hv ht
    have heq : a083758 (m+1) = p := by
      apply hqp.eq_or_lt.resolve_right
      exact fun hlt => hqu (keep hnm (hn.2 _ hq hq' hlt he))
    exact ⟨m+1, heq ▸ step_mem m⟩

lemma hit_of_visit {n m p : ℕ} (hp : p.Prime) (hu : p ∉ seqRev n)
    (hm : p ∈ seqRev m) :
    ∃ i ≥ n, p ∈ seqRev (i+1) ∧
      (concat10 (concatList (seqRev i).reverse) p).Prime := by
  induction m with
  | zero => exact (hu (keep (Nat.zero_le n) hm)).elim
  | succ m ih =>
    have ht : n < m+1 := lt_of_not_ge (fun h => hu (keep h hm))
    rw [cons_step, List.mem_cons] at hm
    rcases hm with he | hprev
    · refine ⟨m, by omega, he.symm ▸ step_mem m, ?_⟩
      rw [he] at hp ⊢
      rw [a_succ'] at hp ⊢
      exact (Nat.sInf_mem (Nat.nonempty_of_pos_sInf hp.pos)).2.2
    · exact ih hprev

theorem first_iff : H2 ↔ ∀ p : ℕ, p.Prime → 5 < p → ∃ i, p ∈ seqRev i := by
  refine ⟨coverage same_class, ?_⟩
  intro h p n hp hbig _ hu _ _
  obtain ⟨m, hm⟩ := h p hp hbig
  obtain ⟨i, hi, _, ht⟩ := hit_of_visit hp hu hm
  exact ⟨i, hi, ht⟩

end

section

lemma live_of_coverage (h : ∀ p : ℕ, p.Prime → 5 < p → ∃ i, p ∈ seqRev i) :
    OMA.R_oeis_a338073_R1.H1 := by
  intro n
  by_contra hh
  have hb : ∀ L : List ℕ, ∃ b : ℕ, ∀ q ∈ L, q < b := by
    intro L
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons x L ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨max (x+1) b, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · exact lt_of_lt_of_le (hb q hq) (le_max_right _ _)
  obtain ⟨b, hb⟩ := hb (seqRev n)
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (b+6)
  obtain ⟨i, hi⟩ := h p hp' (by omega)
  have hf := frozen hh (le_max_left n i)
  have := hb p ((hf.2 p hp').mp (keep (le_max_right n i) hi))
  omega

-- Credit: @survexman (identities and the forward rank argument, adapted).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6163c4bbe824d62fe9994e343f4b6d7190223316/reductions/oeis-a338073.R1.lean#L20-L21 (via LTS Wiki)
lemma a_zero' : a083758 0 = 2 := by
  simp [a083758, seqRev]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6163c4bbe824d62fe9994e343f4b6d7190223316/reductions/oeis-a338073.R1.lean#L23-L40 (via LTS Wiki)
lemma mem_seqRev' (m n : ℕ) : m ∈ seqRev n ↔ ∃ i ≤ n, a083758 i = m := by
  induction n with
  | zero =>
    simp only [seqRev, List.mem_singleton, Nat.le_zero, exists_eq_left, a_zero']
    exact eq_comm
  | succ n ih =>
    rw [seqRev_succ', List.mem_cons, ih, ← a_succ']
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_or_ge i (n + 1) with hlt | hge
      · exact Or.inr ⟨i, by omega, h⟩
      · left
        have : i = n + 1 := by omega
        subst this
        exact h.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6163c4bbe824d62fe9994e343f4b6d7190223316/reductions/oeis-a338073.R1.lean#L79-L82 (via LTS Wiki)
lemma primeCounting_prime' (q : ℕ) (hq : q.Prime) :
    Nat.primeCounting q = Nat.count Nat.Prime q + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  simp [hq]

lemma rank_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : Nat.primeCounting p = Nat.primeCounting q) : p = q := by
  rw [primeCounting_prime' _ hp, primeCounting_prime' _ hq] at he
  have hc : Nat.count Nat.Prime p = Nat.count Nat.Prime q := by omega
  rw [← Nat.nth_count hp, ← Nat.nth_count hq, hc]

lemma entry_prime (h : OMA.R_oeis_a338073_R1.H1) (n : ℕ) :
    (a083758 n).Prime ∧ a083758 n ≠ 5 := by
  cases n with
  | zero => rw [a_zero']; decide
  | succ n =>
    obtain ⟨hp, hu, ht⟩ := selected h n
    refine ⟨hp, ?_⟩
    by_cases hn : 1 ≤ n
    · exact ne_of_gt (large_fresh hn hp hu ht)
    · have hn0 : n = 0 := by omega
      subst n
      have hs := start
      rw [show 1 = 0+1 from rfl, cons_step, List.cons.injEq] at hs
      rw [hs.1]
      decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6163c4bbe824d62fe9994e343f4b6d7190223316/reductions/oeis-a338073.R1.lean#L96-L189 (via LTS Wiki)
lemma permutation_of_coverage (h : ∀ p : ℕ, p.Prime → 5 < p → ∃ i, p ∈ seqRev i) :
    Function.Injective a ∧ Set.range a = {m : ℕ | 0 < m ∧ m ≠ 3} := by
  have hl := live_of_coverage h
  have hmem := selected hl
  have hprime (n : ℕ) := (entry_prime hl n).1
  have hne5 (n : ℕ) := (entry_prime hl n).2
  have hinj : Function.Injective a083758 := by
    have key : ∀ i j : ℕ, i < j → a083758 i ≠ a083758 j := by
      intro i j hij heq
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      apply (hmem k).2.1
      rw [mem_seqRev']
      exact ⟨i, by omega, heq⟩
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (key i j h)
    · exact h
    · exact absurd hij.symm (key j i h)
  refine ⟨fun i j hij => hinj (rank_inj (hprime i) (hprime j) hij), ?_⟩
  ext m
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, rfl⟩
    change 0 < Nat.primeCounting (a083758 n) ∧ Nat.primeCounting (a083758 n) ≠ 3
    refine ⟨by rw [primeCounting_prime' _ (hprime n)]; omega, fun he => ?_⟩
    exact hne5 n (rank_inj (hprime n) (by decide) (he.trans (by decide)))
  · rintro ⟨hm0, hm3⟩
    let q := Nat.nth Nat.Prime (m-1)
    have hq : q.Prime := Nat.prime_nth_prime _
    have hcq : Nat.count Nat.Prime q = m-1 := Nat.primeCounting'_nth_eq _
    have hpiq : Nat.primeCounting q = m := by
      rw [primeCounting_prime' _ hq, hcq]; omega
    have hq5 : q ≠ 5 := by
      intro he
      rw [he, show Nat.primeCounting 5 = 3 by decide] at hpiq
      omega
    have hex : ∃ n, q ∈ seqRev n := by
      by_cases hq' : 5 < q
      · exact h q hq hq'
      · have h2 := hq.two_le
        have h4 : q ≠ 4 := by intro he; rw [he] at hq; exact (by decide : ¬ Nat.Prime 4) hq
        refine ⟨1, ?_⟩
        rw [start]
        simp
        omega
    obtain ⟨n, hn⟩ := hex
    obtain ⟨i, _, hi⟩ := (mem_seqRev' q n).mp hn
    exact ⟨i, by rw [a, hi, hpiq]⟩

/-- The single opportunity for each remaining prime suffices for the
original rank permutation, and is also necessary. -/
theorem permutation_iff : H2 ↔
    Function.Injective a ∧ Set.range a = {m : ℕ | 0 < m ∧ m ≠ 3} := by
  rw [first_iff]
  refine ⟨permutation_of_coverage, ?_⟩
  rintro ⟨_, hr⟩
  have hl : OMA.R_oeis_a338073_R1.H1 := by
    intro n
    by_contra hh
    have hpos : a (n+1) ∈ Set.range a := ⟨_, rfl⟩
    rw [hr] at hpos
    have h : 0 < a (n+1) := hpos.1
    rw [a, (stopped hh).1, show Nat.primeCounting 0 = 0 by decide] at h
    omega
  intro p hp hbig
  have hm : Nat.primeCounting p ∈ Set.range a := by
    rw [hr]
    refine ⟨by rw [primeCounting_prime' _ hp]; omega, fun he => ?_⟩
    exact (ne_of_gt hbig) (rank_inj hp (by decide) (he.trans (by decide)))
  obtain ⟨i, hi⟩ := hm
  exact ⟨i, (mem_seqRev' p i).mpr ⟨i, le_rfl, rank_inj (entry_prime hl i).1 hp hi⟩⟩

end

section

/-- A successful suffix at its own selection, or at a later stage
where the actual choice is at least as large, has one more success
with a strictly larger actual choice. -/
def H3 : Prop :=
  ∀ (p n : ℕ), p.Prime → p ≠ 2 → p ≠ 5 → p ∈ seqRev (n+1) →
    p ≤ a083758 (n+1) → (concat10 (concatList (seqRev n).reverse) p).Prime →
    ∃ m > n, a083758 (n+1) < a083758 (m+1) ∧
      (p = 3 ∨ p % 3 = m % 2 + 1) ∧ (concat10 (concatList (seqRev m).reverse) p).Prime

lemma cofinal_visits (h : OMA.R_oeis_a338073_R1.H2) :
    OMA.R_oeis_a338073_R1.H1 :=
  live_of_pair (h 7 (by decide) (by decide) (by decide))
    (h 11 (by decide) (by decide) (by decide))

lemma returns (h : OMA.R_oeis_a338073_R1.H2) : H3 := by
  intro p n hp hp2 hp5 _ _ _
  have hl := cofinal_visits h
  obtain ⟨b, hb⟩ := escapes hl (a083758 (n+1))
  obtain ⟨m, hm, ht⟩ := h p hp hp2 hp5 (max b (n+1))
  refine ⟨m, by omega, hb m (by omega), ?_, ht⟩
  by_cases h3 : p = 3
  · exact Or.inl h3
  have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
  have h2 := hp.two_le
  have hm' : 1 ≤ m := by omega
  exact Or.inr ((compatible hm' hp (by omega) ht).trans (schedule hl hm'))

lemma iterate_returns (h₃ : H3) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (i : ℕ) (hi : a083758 (i+1) = p)
    (hi' : (concat10 (concatList (seqRev i).reverse) p).Prime) :
    ∀ N : ℕ, ∃ n ≥ N, p ∈ seqRev (n+1) ∧ p ≤ a083758 (n+1) ∧
      (concat10 (concatList (seqRev n).reverse) p).Prime := by
  intro N
  induction N with
  | zero => exact ⟨i, Nat.zero_le _, hi ▸ step_mem i, hi.ge, hi'⟩
  | succ N ih =>
    obtain ⟨n, hn, hu, hq, ht⟩ := ih
    obtain ⟨m, hm, hgt, _, hmt⟩ := h₃ p n hp hp2 hp5 hu hq ht
    exact ⟨m, by omega, keep (by omega : n+1 ≤ m+1) hu, hq.trans hgt.le, hmt⟩

theorem converse (h : OMA.R_oeis_a338073_R1.H2) : H2 ∧ H3 := by
  refine ⟨?_, returns h⟩
  intro p n hp hbig _ _ _ _
  exact h p hp (by omega) (by omega) n

end

theorem main : H1 → H2 → H3 → OMA.R_oeis_a338073_R1.H2 := by
  intro h₁ h₂ h₃ p hp hp2 hp5 N
  have hall := coverage h₁ h₂
  have hv : ∃ n, p ∈ seqRev n := by
    by_cases h3 : p = 3
    · exact ⟨1, by rw [start, h3]; simp⟩
    have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
    have h2 := hp.two_le
    exact hall p hp (by omega)
  obtain ⟨n, hn⟩ := hv
  obtain ⟨i, _, hi⟩ := (mem_seqRev' p n).mp hn
  cases i with
  | zero => rw [a_zero'] at hi; exact (hp2 hi.symm).elim
  | succ i =>
    have ht := (selected (live_of_coverage hall) i).2.2
    rw [hi] at ht
    obtain ⟨m, hm, _, _, hmt⟩ := iterate_returns h₃ p hp hp2 hp5 i hi ht N
    exact ⟨m, hm, hmt⟩

end OMA.R_oeis_a338073_R1_H2_R1
