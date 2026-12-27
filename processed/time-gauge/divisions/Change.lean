import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Unique

/- When the rest changes relative to the clock. The clock is found in a
   state `φ` moved by the clock energy for a time `t`, and the state of
   the rest is read off the physical vector. That state obeys
   Schrödinger's equation with the energy of the rest. It changes, as a
   ray, for some `φ` and `t` exactly when two energies carry weight.
   When it changes there are two admissible divisions that are not
   equivalent. Seen from some admissible division nothing changes, and
   with two shared energies the rest changes seen from another. -/
namespace Change
open Matrix Divisions
open scoped Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m n : ι → ℕ) (ε : ι → ℝ)

/-- A state of a part moved by the energy of the part for a time `t`.
    For the clock this is its state at the reading `t`. -/
noncomputable def moved (k : ι → ℕ) (ε : ι → ℝ) (t : ℝ) (φ : Levels k → ℂ) : Levels k → ℂ :=
  fun p => Complex.exp (-(Complex.I * (ε p.1 : ℂ) * (t : ℂ))) * φ p

/-- The state of the rest when the clock is found in the state `φ`. It
    is not brought to length one. -/
noncomputable def conditional (φ : Levels m → ℂ) (Ω : Levels m × Levels n → ℂ) : Levels n → ℂ :=
  fun q => ∑ p, star (φ p) * Ω (p, q)

/-- The energy `e` carries weight in the vector `Ω`. -/
def Populated (Ω : Levels m × Levels n → ℂ) (e : ι) : Prop :=
  ∃ (i : Fin (m e)) (j : Fin (n e)), Ω (⟨e, i⟩, ⟨e, j⟩) ≠ 0

/-- The rest changes relative to the clock: for some state of the clock
    and some reading, the state of the rest is not the one at reading
    zero times a number. -/
def Changes (Ω : Levels m × Levels n → ℂ) : Prop :=
  ∃ (φ : Levels m → ℂ) (t : ℝ), ∀ c : ℂ,
    conditional m n (moved m ε t φ) Ω ≠ c • conditional m n φ Ω

/-- The conjugate of a phase. -/
theorem phase (x t : ℝ) :
    star (Complex.exp (-(Complex.I * (x : ℂ) * (t : ℂ))))
      = Complex.exp (-(Complex.I * ((-x : ℝ) : ℂ) * (t : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

/-- A physical vector vanishes between levels of different energies. -/
theorem support (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) (p : Levels m) (q : Levels n) (h : p.1 ≠ q.1) :
    Ω (p, q) = 0 := by
  have z := congrFun hΩ (p, q)
  unfold constraint Kernel.energy at z
  rw [Splits.constraint_diagonal, mulVec_diagonal] at z
  refine (mul_eq_zero.mp z).resolve_left fun k => h (hε ?_)
  have k' : (ε p.1 : ℂ) = (ε q.1 : ℂ) := by
    simp only [Pi.neg_apply, Complex.ofReal_neg] at k
    exact add_neg_eq_zero.mp k
  exact_mod_cast k'

/-- **Schrödinger's equation in the reading of the clock.** For a
    physical vector, the state of the rest at the reading `t` is its
    state at reading zero moved by the energy of the rest for the time
    `t`. -/
theorem schrodinger (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) (φ : Levels m → ℂ) (t : ℝ) :
    conditional m n (moved m ε t φ) Ω = moved n (-ε) t (conditional m n φ Ω) := by
  funext q
  unfold conditional moved
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p.1 = q.1
  · rw [star_mul', phase, h, Pi.neg_apply]
    ring
  · rw [support m n ε hε Ω hΩ p q h, mul_zero, mul_zero, mul_zero]

/-- At an energy without weight the state of the rest vanishes. -/
theorem silent (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) (φ : Levels m → ℂ) (q : Levels n)
    (h : ¬ Populated m n Ω q.1) : conditional m n φ Ω q = 0 := by
  unfold conditional
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases k : p.1 = q.1
  · obtain ⟨e, i⟩ := p
    obtain ⟨f, j⟩ := q
    simp only at k
    subst k
    have z : Ω (⟨e, i⟩, ⟨e, j⟩) = 0 := by
      by_contra nz
      exact h ⟨i, j, nz⟩
    rw [z, mul_zero]
  · rw [support m n ε hε Ω hΩ p q k, mul_zero]

/-- **With one energy nothing changes.** If a single energy carries
    weight, the state of the rest at any reading is its state at reading
    zero times a phase. -/
theorem frozen (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) (e : ι) (h : ∀ e', e' ≠ e → ¬ Populated m n Ω e')
    (φ : Levels m → ℂ) (t : ℝ) :
    conditional m n (moved m ε t φ) Ω
      = Complex.exp (Complex.I * (ε e : ℂ) * (t : ℂ)) • conditional m n φ Ω := by
  rw [schrodinger m n ε hε Ω hΩ]
  funext q
  by_cases k : q.1 = e
  · have x : -(Complex.I * (((-ε) e : ℝ) : ℂ) * (t : ℂ)) = Complex.I * (ε e : ℂ) * (t : ℂ) := by
      rw [Pi.neg_apply, Complex.ofReal_neg]
      ring
    unfold moved
    rw [k, x]
    rfl
  · unfold moved
    rw [Pi.smul_apply, silent m n ε hε Ω hΩ φ q (h q.1 k), mul_zero, smul_zero]

/-- The state of the rest when the clock is in a sum of two levels. -/
theorem conditional_pair (a b : Levels m) (Ω : Levels m × Levels n → ℂ) (q : Levels n) :
    conditional m n (Pi.single a 1 + Pi.single b 1) Ω q = Ω (a, q) + Ω (b, q) := by
  unfold conditional
  simp [Pi.single_apply, add_mul, Finset.sum_add_distrib, apply_ite (star : ℂ → ℂ)]

/-- **With two energies the rest changes.** If two energies carry
    weight, there are a state of the clock and a reading at which the
    state of the rest is not the one at reading zero times a number. -/
theorem changes (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) (e e' : ι) (hee : e ≠ e') (he : Populated m n Ω e)
    (he' : Populated m n Ω e') : Changes m n ε Ω := by
  obtain ⟨i, j, hij⟩ := he
  obtain ⟨i', j', hij'⟩ := he'
  have d : ε e - ε e' ≠ 0 := sub_ne_zero.mpr fun k => hee (hε k)
  refine ⟨Pi.single ⟨e, i⟩ 1 + Pi.single ⟨e', i'⟩ 1, Real.pi / (ε e - ε e'), fun c hc => ?_⟩
  rw [schrodinger m n ε hε Ω hΩ] at hc
  have v : conditional m n (Pi.single ⟨e, i⟩ 1 + Pi.single ⟨e', i'⟩ 1) Ω ⟨e, j⟩
      = Ω (⟨e, i⟩, ⟨e, j⟩) := by
    rw [conditional_pair, support m n ε hε Ω hΩ ⟨e', i'⟩ ⟨e, j⟩ (Ne.symm hee), add_zero]
  have v' : conditional m n (Pi.single ⟨e, i⟩ 1 + Pi.single ⟨e', i'⟩ 1) Ω ⟨e', j'⟩
      = Ω (⟨e', i'⟩, ⟨e', j'⟩) := by
    rw [conditional_pair, support m n ε hε Ω hΩ ⟨e, i⟩ ⟨e', j'⟩ hee, zero_add]
  have q1 := congrFun hc ⟨e, j⟩
  have q2 := congrFun hc ⟨e', j'⟩
  unfold moved at q1 q2
  rw [Pi.smul_apply, smul_eq_mul, v] at q1
  rw [Pi.smul_apply, smul_eq_mul, v'] at q2
  dsimp only at q1 q2
  have c1 := mul_right_cancel₀ hij q1
  have c2 := mul_right_cancel₀ hij' q2
  have rel : -(Complex.I * (((-ε) e : ℝ) : ℂ) * ((Real.pi / (ε e - ε e') : ℝ) : ℂ))
      = -(Complex.I * (((-ε) e' : ℝ) : ℂ) * ((Real.pi / (ε e - ε e') : ℝ) : ℂ))
        + Real.pi * Complex.I := by
    have d' : (ε e : ℂ) - (ε e' : ℂ) ≠ 0 := by exact_mod_cast d
    simp only [Pi.neg_apply]
    push_cast
    field_simp
    ring
  rw [rel, Complex.exp_add, Complex.exp_pi_mul_I] at c1
  have z : Complex.exp (-(Complex.I * (((-ε) e' : ℝ) : ℂ)
      * ((Real.pi / (ε e - ε e') : ℝ) : ℂ))) = 0 := by
    linear_combination (1 / 2 : ℂ) * c2 - (1 / 2 : ℂ) * c1
  exact Complex.exp_ne_zero _ z

/-- **The rest changes exactly when two energies carry weight.** This is
    Riakhovskiy's remark, for a physical vector. -/
theorem changes_iff (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) :
    Changes m n ε Ω ↔ ∃ e e', e ≠ e' ∧ Populated m n Ω e ∧ Populated m n Ω e' := by
  constructor
  · rintro ⟨φ, t, hc⟩
    by_contra none
    push_neg at none
    by_cases some : ∃ e, Populated m n Ω e
    · obtain ⟨e, he⟩ := some
      exact hc _ (frozen m n ε hε Ω hΩ e (fun e' k => none e e' (Ne.symm k) he) φ t)
    · push_neg at some
      refine hc 0 ?_
      funext q
      rw [silent m n ε hε Ω hΩ _ q (some q.1), Pi.smul_apply,
        silent m n ε hε Ω hΩ _ q (some q.1), smul_zero]
  · rintro ⟨e, e', hee, he, he'⟩
    exact changes m n ε hε Ω hΩ e e' hee he he'

omit [DecidableEq ι] in
/-- Two energies that carry weight are two energies shared by clock and
    rest. -/
theorem shared (Ω : Levels m × Levels n → ℂ) (e e' : ι) (hee : e ≠ e')
    (he : Populated m n Ω e) (he' : Populated m n Ω e') :
    2 ≤ Fintype.card {e // 0 < m e ∧ 0 < n e} := by
  obtain ⟨i, j, -⟩ := he
  obtain ⟨i', j', -⟩ := he'
  exact Fintype.one_lt_card_iff.mpr
    ⟨⟨e, i.pos, j.pos⟩, ⟨e', i'.pos, j'.pos⟩, fun k => hee (congrArg Subtype.val k)⟩

/-- **Where the rest changes, the division is not unique.** If the rest
    changes relative to the clock, for a physical vector of length one,
    there are two admissible divisions that are not equivalent. -/
theorem ambiguous (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) (nΩ : star Ω ⬝ᵥ Ω = 1) (h : Changes m n ε Ω) :
    ∃ W₁ W₂, Admissible m n ε W₁ ∧ Admissible m n ε W₂ ∧ ¬ Equivalent m n ε Ω W₁ W₂ := by
  obtain ⟨e, e', hee, he, he'⟩ := (changes_iff m n ε hε Ω hΩ).mp h
  exact Unique.two_blocks m n ε hε Ω hΩ nΩ (shared m n Ω e e' hee he he')

/-- **The amplitude to return.** The product of the state of the rest at
    reading zero with its state at the reading `t` adds a phase for each
    energy, weighted by the share of that energy. -/
theorem overlap (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) (φ : Levels m → ℂ) (t : ℝ) :
    star (conditional m n φ Ω) ⬝ᵥ conditional m n (moved m ε t φ) Ω
      = ∑ q, Complex.exp (Complex.I * (ε q.1 : ℂ) * (t : ℂ))
          * ((‖conditional m n φ Ω q‖ ^ 2 : ℝ) : ℂ) := by
  rw [schrodinger m n ε hε Ω hΩ]
  unfold dotProduct moved
  refine Finset.sum_congr rfl fun q _ => ?_
  have x : -(Complex.I * (((-ε) q.1 : ℝ) : ℂ) * (t : ℂ)) = Complex.I * (ε q.1 : ℂ) * (t : ℂ) := by
    rw [Pi.neg_apply, Complex.ofReal_neg]
    ring
  rw [x, Pi.star_apply, Complex.star_def, Complex.ofReal_pow, ← Complex.conj_mul']
  ring

/-- A block has weight exactly when one of its entries is not zero. -/
theorem weight_pos_iff {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℂ) :
    0 < Schmidt.weight A ↔ ∃ i j, A i j ≠ 0 := by
  constructor
  · intro h
    by_contra none
    push_neg at none
    have z : Schmidt.weight A = 0 := by
      unfold Schmidt.weight
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        rw [none i j, norm_zero]
        ring
    linarith
  · rintro ⟨i, j, h⟩
    unfold Schmidt.weight
    calc 0 < ‖A i j‖ ^ 2 := pow_pos (norm_pos_iff.mpr h) 2
      _ ≤ ∑ j, ‖A i j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j => ‖A i j‖ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 :=
          Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

omit [Fintype ι] in
/-- The vector with a given label, at two levels of one energy. -/
theorem model_apply (s : ∀ e, Fin (min (m e) (n e)) → ℝ) (e : ι) (i : Fin (m e))
    (j : Fin (n e)) :
    model m n s (⟨e, i⟩, ⟨e, j⟩) = Schmidt.diag (m e) (n e) (s e) i j := by
  show blockDiagonal' (Orbits.model m n s) ⟨e, i⟩ ⟨e, j⟩ = _
  rw [blockDiagonal'_apply_eq]
  rfl

omit [Fintype ι] in
/-- In the vector with a given label an energy carries weight exactly
    when its coefficients do not all vanish. -/
theorem populated_model (s : ∀ e, Fin (min (m e) (n e)) → ℝ) (pos : ∀ e k, 0 ≤ s e k)
    (e : ι) : Populated m n (model m n s) e ↔ 0 < ∑ k, s e k := by
  rw [← Schmidt.diag_weight (s e) (pos e), weight_pos_iff]
  unfold Populated
  simp only [model_apply]

/-- **The label says whether the rest changes.** Seen from a division
    with the label `s`, the rest changes relative to the clock exactly
    when two energies have coefficients that do not all vanish. -/
theorem label_changes_iff (hε : Function.Injective ε) (s : ∀ e, Fin (min (m e) (n e)) → ℝ)
    (hs : s ∈ Family.Labels fun e => min (m e) (n e)) :
    Changes m n ε (model m n s)
      ↔ ∃ e e', e ≠ e' ∧ 0 < ∑ k, s e k ∧ 0 < ∑ k, s e' k := by
  rw [changes_iff m n ε hε _ (model_physical m n ε hε s)]
  simp only [populated_model m n s hs.2.1]

/-- A label that puts the whole share `w e` of each energy on its first
    coefficient. -/
def spike (r : ι → ℕ) (w : ι → ℝ) : ∀ e, Fin (r e) → ℝ :=
  fun e k => if (k : ℕ) = 0 then w e else 0

omit [Fintype ι] [DecidableEq ι] in
theorem spike_sum (r : ι → ℕ) (w : ι → ℝ) (e : ι) (zero : r e = 0 → w e = 0) :
    ∑ k, spike r w e k = w e := by
  rcases Nat.eq_zero_or_pos (r e) with h | h
  · rw [zero h]
    haveI : IsEmpty (Fin (r e)) := by
      rw [h]
      infer_instance
    exact Finset.sum_of_isEmpty _
  · unfold spike
    rw [Finset.sum_eq_single (⟨0, h⟩ : Fin (r e))]
    · simp
    · intro k _ hk
      have nz : (k : ℕ) ≠ 0 := fun z => hk (Fin.ext z)
      simp [nz]
    · simp

omit [DecidableEq ι] in
/-- **Every sharing of the weight among the shared energies is a
    label.** -/
theorem spike_mem (r : ι → ℕ) (w : ι → ℝ) (pos : ∀ e, 0 ≤ w e) (zero : ∀ e, r e = 0 → w e = 0)
    (one : ∑ e, w e = 1) : spike r w ∈ Family.Labels r := by
  refine ⟨fun e k l hkl => ?_, fun e k => ?_, ?_⟩
  · show (if (l : ℕ) = 0 then w e else 0) ≤ (if (k : ℕ) = 0 then w e else 0)
    by_cases hl : (l : ℕ) = 0
    · have hk : (k : ℕ) = 0 := by
        have := Fin.le_def.mp hkl
        omega
      rw [if_pos hl, if_pos hk]
    · rw [if_neg hl]
      split_ifs
      · exact pos e
      · exact le_rfl
  · show 0 ≤ (if (k : ℕ) = 0 then w e else 0)
    split_ifs
    · exact pos e
    · exact le_rfl
  · rw [← one]
    exact Finset.sum_congr rfl fun e _ => spike_sum r w e (zero e)

/-- A physical vector of length one needs an energy shared by clock and
    rest. -/
theorem shared_energy (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) (nΩ : star Ω ⬝ᵥ Ω = 1) :
    ∃ e, 0 < min (m e) (n e) := by
  obtain ⟨A, nA, -⟩ := blocks_of_physical m n ε hε Ω hΩ nΩ
  obtain ⟨s, hs, -⟩ := Orbits.label_exists m n A nA
  by_contra none
  push_neg at none
  have z : ∑ e, ∑ k, s e k = 0 := Finset.sum_eq_zero fun e _ => by
    haveI : IsEmpty (Fin (min (m e) (n e))) := by
      rw [Nat.le_zero.mp (none e)]
      infer_instance
    exact Finset.sum_of_isEmpty _
  have o := hs.2.2
  linarith

/-- **Seen from some admissible division nothing changes.** For every
    physical vector of length one there is a symmetry `M` of the
    constraint such that, seen from the division moved by `M`, the state
    of the rest stays the same ray at every reading. -/
theorem still (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) (nΩ : star Ω ⬝ᵥ Ω = 1) :
    ∃ M ∈ unitaryGroup (Levels m × Levels n) ℂ,
      constraint m n ε * M = M * constraint m n ε ∧ ¬ Changes m n ε (star M *ᵥ Ω) := by
  obtain ⟨e, he⟩ := shared_energy m n ε hε Ω hΩ nΩ
  have hs : spike (fun e => min (m e) (n e)) (Pi.single e 1)
      ∈ Family.Labels fun e => min (m e) (n e) := by
    refine spike_mem _ _ (fun x => ?_) (fun x hx => ?_) (by simp)
    · rw [Pi.single_apply]
      split_ifs <;> norm_num
    · have ne : x ≠ e := fun k => by
        rw [k] at hx
        omega
      rw [Pi.single_apply, if_neg ne]
  obtain ⟨W, -, M, hM, u, -, v, -, c, -, o⟩ := label_reached m n ε hε Ω hΩ nΩ _ hs
  refine ⟨M, hM, c, ?_⟩
  rw [← o, mulVec_mulVec, mem_unitaryGroup_iff'.mp hM, one_mulVec,
    label_changes_iff m n ε hε _ hs]
  rintro ⟨a, b, hab, ha, hb⟩
  have key : ∀ x, 0 < ∑ k, spike (fun e => min (m e) (n e)) (Pi.single e (1 : ℝ)) x k → x = e := by
    intro x hx
    by_contra ne
    have z : ∑ k, spike (fun e => min (m e) (n e)) (Pi.single e (1 : ℝ)) x k = 0 := by
      rw [spike_sum (fun e => min (m e) (n e)) (Pi.single e (1 : ℝ)) x
        (fun _ => by rw [Pi.single_apply, if_neg ne]), Pi.single_apply, if_neg ne]
    linarith
  exact hab ((key a ha).trans (key b hb).symm)

/-- **With two shared energies the rest changes seen from some
    admissible division.** -/
theorem moving (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) (nΩ : star Ω ⬝ᵥ Ω = 1)
    (h : 2 ≤ Fintype.card {e // 0 < m e ∧ 0 < n e}) :
    ∃ M ∈ unitaryGroup (Levels m × Levels n) ℂ,
      constraint m n ε * M = M * constraint m n ε ∧ Changes m n ε (star M *ᵥ Ω) := by
  obtain ⟨⟨e, he⟩, ⟨e', he'⟩, hee⟩ := Fintype.one_lt_card_iff.mp h
  have ne : e ≠ e' := fun k => hee (Subtype.ext k)
  have re : 0 < min (m e) (n e) := lt_min he.1 he.2
  have re' : 0 < min (m e') (n e') := lt_min he'.1 he'.2
  have we : (Pi.single e (1 / 2 : ℝ) + Pi.single e' (1 / 2 : ℝ) : ι → ℝ) e = 1 / 2 := by
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_apply, if_neg ne, add_zero]
  have we' : (Pi.single e (1 / 2 : ℝ) + Pi.single e' (1 / 2 : ℝ) : ι → ℝ) e' = 1 / 2 := by
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_apply, if_neg (Ne.symm ne), zero_add]
  have hs : spike (fun e => min (m e) (n e)) (Pi.single e (1 / 2) + Pi.single e' (1 / 2))
      ∈ Family.Labels fun e => min (m e) (n e) := by
    refine spike_mem _ _ (fun x => ?_) (fun x hx => ?_) ?_
    · rw [Pi.add_apply, Pi.single_apply, Pi.single_apply]
      split_ifs <;> norm_num
    · have n1 : x ≠ e := fun k => by
        rw [k] at hx
        omega
      have n2 : x ≠ e' := fun k => by
        rw [k] at hx
        omega
      rw [Pi.add_apply, Pi.single_apply, Pi.single_apply, if_neg n1, if_neg n2, add_zero]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        if_true]
      norm_num
  obtain ⟨W, -, M, hM, u, -, v, -, c, -, o⟩ := label_reached m n ε hε Ω hΩ nΩ _ hs
  refine ⟨M, hM, c, ?_⟩
  rw [← o, mulVec_mulVec, mem_unitaryGroup_iff'.mp hM, one_mulVec,
    label_changes_iff m n ε hε _ hs]
  refine ⟨e, e', ne, ?_, ?_⟩
  · rw [spike_sum (fun e => min (m e) (n e)) _ e (fun z => absurd z re.ne'), we]
    norm_num
  · rw [spike_sum (fun e => min (m e) (n e)) _ e' (fun z => absurd z re'.ne'), we']
    norm_num

#print axioms phase
#print axioms support
#print axioms schrodinger
#print axioms silent
#print axioms frozen
#print axioms conditional_pair
#print axioms changes
#print axioms changes_iff
#print axioms shared
#print axioms ambiguous
#print axioms overlap
#print axioms weight_pos_iff
#print axioms model_apply
#print axioms populated_model
#print axioms label_changes_iff
#print axioms spike_sum
#print axioms spike_mem
#print axioms shared_energy
#print axioms still
#print axioms moving
end Change
