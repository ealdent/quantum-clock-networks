import Change

/- The example with two levels, as an instance of the theorems. The
   clock has the energies 0 and 1 and the rest has 0 and -1, one level
   each. A label is a share `w` of the weight at the first energy and
   `1 - w` at the second. For every physical vector of length one there
   is an admissible division for each `w` between 0 and 1, and no two of
   them are equivalent. Seen from the division with the share `w`, the
   rest is found again in its first state at the reading `t` with
   probability `1 - 4 w (1 - w) sin² (t / 2)`. -/
namespace Example
open Matrix Divisions Change

/-- The first entry of the diagonal form of a block is the root of its
    first coefficient. -/
theorem diag_first {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (s : Fin (min m n) → ℝ) :
    Schmidt.diag m n s ⟨0, hm⟩ ⟨0, hn⟩ = ((Real.sqrt (s ⟨0, lt_min hm hn⟩) : ℝ) : ℂ) := by
  unfold Schmidt.diag
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, conjTranspose_apply, Schmidt.emb, of_apply]
  rw [Finset.sum_eq_single (⟨0, lt_min hm hn⟩ : Fin (min m n))]
  · simp
  · intro k _ hk
    have nz : ¬ (0 : ℕ) = (k : ℕ) := fun z => hk (Fin.ext z.symm)
    simp [nz]
  · simp

/-- Moving a state by the energy of its part keeps its length. -/
theorem length_kept {ι : Type*} [Fintype ι] (k : ι → ℕ) (ε : ι → ℝ) (t : ℝ)
    (ψ : Levels k → ℂ) : star (moved k ε t ψ) ⬝ᵥ moved k ε t ψ = star ψ ⬝ᵥ ψ := by
  unfold dotProduct moved
  refine Finset.sum_congr rfl fun q _ => ?_
  have one : Complex.exp (-(Complex.I * ((-(ε q.1) : ℝ) : ℂ) * (t : ℂ)))
      * Complex.exp (-(Complex.I * (ε q.1 : ℂ) * (t : ℂ))) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  rw [Pi.star_apply, Pi.star_apply, star_mul', phase]
  linear_combination (star (ψ q) * ψ q) * one

/-- One level at each of two energies. -/
abbrev one : Fin 2 → ℕ := fun _ => 1

/-- The clock has the energies 0 and 1, and the rest 0 and -1. -/
noncomputable abbrev ε : Fin 2 → ℝ := fun e => ((e : ℕ) : ℝ)

theorem ε_injective : Function.Injective ε := fun _ _ h => Fin.ext (Nat.cast_injective h)

/-- The level of a part at the energy `e`. -/
def lvl (e : Fin 2) : Levels one := ⟨e, ⟨0, Nat.one_pos⟩⟩

/-- A sum over the levels of a part has two terms. -/
theorem sum_levels (f : Levels one → ℂ) : ∑ q, f q = f (lvl 0) + f (lvl 1) := by
  rw [Fintype.sum_sigma, Fin.sum_univ_two]
  have term : ∀ e : Fin 2, ∑ i : Fin (one e), f ⟨e, i⟩ = f (lvl e) := fun e =>
    Finset.sum_eq_single_of_mem (⟨0, Nat.one_pos⟩ : Fin (one e)) (Finset.mem_univ _)
      fun i _ hi => absurd (Fin.ext (Nat.lt_one_iff.mp i.2)) hi
  rw [term 0, term 1]

/-- The label with the share `w` of the weight at the first energy and
    `1 - w` at the second. -/
noncomputable def lab (w : ℝ) : ∀ e : Fin 2, Fin (min (one e) (one e)) → ℝ :=
  spike (fun e => min (one e) (one e)) ![w, 1 - w]

theorem lab_mem (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    lab w ∈ Family.Labels fun e => min (one e) (one e) := by
  refine spike_mem _ _ (fun e => ?_) (fun e he => ?_) ?_
  · fin_cases e
    · simpa using h0
    · simpa using h1
  · simp at he
  · simp [Fin.sum_univ_two]

/-- The share at each energy. -/
theorem share (w : ℝ) (e : Fin 2) : ∑ k, lab w e k = ![w, 1 - w] e :=
  spike_sum (fun e => min (one e) (one e)) ![w, 1 - w] e (fun z => by simp at z)

/-- Different shares are different labels. -/
theorem lab_injective (w w' : ℝ) (h : lab w = lab w') : w = w' := by
  have z := share w 0
  rw [h, share] at z
  simpa using z.symm

/-- **A line of divisions.** For every physical vector of length one
    there is an admissible division for each share `w` between 0 and 1,
    and two of them are equivalent only if their shares agree. -/
theorem family (Ω : Levels one × Levels one → ℂ) (hΩ : constraint one one ε *ᵥ Ω = 0)
    (nΩ : star Ω ⬝ᵥ Ω = 1) :
    ∃ W : ℝ → Matrix (Levels one × Levels one) (Levels one × Levels one) ℂ,
      (∀ w, 0 ≤ w → w ≤ 1 → Admissible one one ε (W w) ∧ HasLabel one one ε Ω (W w) (lab w)) ∧
      ∀ w w', 0 ≤ w → w ≤ 1 → 0 ≤ w' → w' ≤ 1 →
        Equivalent one one ε Ω (W w) (W w') → w = w' := by
  have key : ∀ w : ℝ, ∃ W, 0 ≤ w → w ≤ 1 →
      Admissible one one ε W ∧ HasLabel one one ε Ω W (lab w) := by
    intro w
    by_cases h : 0 ≤ w ∧ w ≤ 1
    · obtain ⟨W, a, l⟩ :=
        label_reached one one ε ε_injective Ω hΩ nΩ (lab w) (lab_mem w h.1 h.2)
      exact ⟨W, fun _ _ => ⟨a, l⟩⟩
    · exact ⟨1, fun a b => absurd ⟨a, b⟩ h⟩
  choose W hW using key
  refine ⟨W, hW, fun w w' a b a' b' eq => lab_injective w w' ?_⟩
  exact label_eq one one ε ε_injective Ω nΩ (W w) (W w') (lab w) (lab w') (lab_mem w a b)
    (lab_mem w' a' b') (hW w a b).2 (hW w' a' b').2 eq

/-- **Whether the rest changes.** Seen from the division with the share
    `w`, the rest changes relative to the clock exactly when `w` is
    neither 0 nor 1. -/
theorem changes_iff (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    Changes one one ε (model one one (lab w)) ↔ 0 < w ∧ w < 1 := by
  rw [label_changes_iff one one ε ε_injective _ (lab_mem w h0 h1)]
  simp only [share]
  constructor
  · rintro ⟨e, e', hee, he, he'⟩
    fin_cases e <;> fin_cases e' <;> simp at hee he he' <;> constructor <;> linarith
  · rintro ⟨a, b⟩
    exact ⟨0, 1, by decide, by simpa using a, by simpa using b⟩

/-- The clock in the sum of its two levels. -/
def both : Levels one → ℂ := fun _ => 1

/-- The state of the rest, seen from the division with the share `w`,
    when the clock is found in the sum of its two levels. -/
theorem state (w : ℝ) (e : Fin 2) :
    conditional one one both (model one one (lab w)) (lvl e)
      = ((Real.sqrt (![w, 1 - w] e) : ℝ) : ℂ) := by
  have first : lab w e ⟨0, lt_min Nat.one_pos Nat.one_pos⟩ = ![w, 1 - w] e := by
    unfold lab spike
    exact if_pos rfl
  have same : model one one (lab w) (lvl e, lvl e) = ((Real.sqrt (![w, 1 - w] e) : ℝ) : ℂ) := by
    rw [← first]
    exact (model_apply one one (lab w) e ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩).trans
      (diag_first Nat.one_pos Nat.one_pos (lab w e))
  have other : ∀ f : Fin 2, f ≠ e → model one one (lab w) (lvl f, lvl e) = 0 := fun f hf =>
    support one one ε ε_injective _ (model_physical one one ε ε_injective _) (lvl f) (lvl e) hf
  unfold conditional both
  rw [sum_levels]
  fin_cases e
  · rw [other 1 (by decide)]
    simpa using same
  · rw [other 0 (by decide)]
    simpa using same

/-- A root as a complex number has the square of its length back. -/
theorem root (x : ℝ) (hx : 0 ≤ x) : ‖((Real.sqrt x : ℝ) : ℂ)‖ ^ 2 = x := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hx]

/-- The state of the rest at reading zero has length one. -/
theorem unit (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    star (conditional one one both (model one one (lab w)))
      ⬝ᵥ conditional one one both (model one one (lab w)) = 1 := by
  unfold dotProduct
  rw [sum_levels, Pi.star_apply, Pi.star_apply, state, state, Complex.star_def,
    Complex.conj_mul', Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, root _ (by simpa using h0), root _ (by simpa using h1)]
  simp

/-- The state of the rest at the reading `t` has length one. -/
theorem unit_at (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) (t : ℝ) :
    star (conditional one one (moved one ε t both) (model one one (lab w)))
      ⬝ᵥ conditional one one (moved one ε t both) (model one one (lab w)) = 1 := by
  rw [schrodinger one one ε ε_injective _ (model_physical one one ε ε_injective _), length_kept]
  exact unit w h0 h1

/-- **The probability to return.** Seen from the division with the share
    `w`, the rest is found again in its first state at the reading `t`
    with probability `1 - 4 w (1 - w) sin² (t / 2)`. -/
theorem returns (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) (t : ℝ) :
    Complex.normSq (star (conditional one one both (model one one (lab w)))
        ⬝ᵥ conditional one one (moved one ε t both) (model one one (lab w)))
      = 1 - 4 * w * (1 - w) * Real.sin (t / 2) ^ 2 := by
  rw [overlap one one ε ε_injective _ (model_physical one one ε ε_injective _), sum_levels,
    state, state, root _ (by simpa using h0), root _ (by simpa using h1)]
  have amp : Complex.exp (Complex.I * ((ε (lvl 0).1 : ℝ) : ℂ) * (t : ℂ)) * ((![w, 1 - w] 0 : ℝ) : ℂ)
      + Complex.exp (Complex.I * ((ε (lvl 1).1 : ℝ) : ℂ) * (t : ℂ)) * ((![w, 1 - w] 1 : ℝ) : ℂ)
      = ((w + (1 - w) * Real.cos t : ℝ) : ℂ) + (((1 - w) * Real.sin t : ℝ) : ℂ) * Complex.I := by
    have e0 : Complex.I * ((ε (lvl 0).1 : ℝ) : ℂ) * (t : ℂ) = 0 := by simp [lvl]
    have e1 : Complex.I * ((ε (lvl 1).1 : ℝ) : ℂ) * (t : ℂ) = (t : ℂ) * Complex.I := by
      simp [lvl, mul_comm]
    rw [e0, e1, Complex.exp_zero, Complex.exp_mul_I]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  rw [amp, Complex.normSq_add_mul_I]
  have c := Real.cos_two_mul (t / 2)
  have s := Real.sin_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring] at c s
  rw [c, s]
  linear_combination (4 * (1 - w) ^ 2 * Real.cos (t / 2) ^ 2 + 4 * w * (1 - w))
    * Real.sin_sq_add_cos_sq (t / 2)

/-- At the reading `π` the probability is `1 - 4 w (1 - w)`: zero for
    equal shares and one when a single energy carries the weight. -/
theorem at_pi (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    Complex.normSq (star (conditional one one both (model one one (lab w)))
        ⬝ᵥ conditional one one (moved one ε Real.pi both) (model one one (lab w)))
      = 1 - 4 * w * (1 - w) := by
  rw [returns w h0 h1, Real.sin_pi_div_two]
  ring

#print axioms diag_first
#print axioms length_kept
#print axioms ε_injective
#print axioms sum_levels
#print axioms lab_mem
#print axioms share
#print axioms lab_injective
#print axioms family
#print axioms changes_iff
#print axioms state
#print axioms root
#print axioms unit
#print axioms unit_at
#print axioms returns
#print axioms at_pi
end Example
