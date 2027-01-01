import ScaleQuantumRegularity

/-! # Fixed effects and observable predictions

An arbitrary operator on a time slice pulls back to the physical kernel.
In initial-state coordinates this is precisely Heisenberg transport.
The coordinate projections supply normalized Born probabilities.
-/
noncomputable section

namespace ADM.Quantum.ScaleQuantum
open Set Filter ComplexConjugate
open scoped Topology ContDiff InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H : ℝ → ι → ι → ℂ} {J K : Set ℝ} {κ s t : ℝ}
variable {ψ φ : ℝ → State ι}

/-- Born weight of the p outcome. For unit vectors this is a probability. -/
def probability (p : ι) (x : State ι) : ℝ := ‖x p‖ ^ 2

omit [DecidableEq ι] in
theorem probability_sum (x : State ι) : ∑ p, probability p x = ‖x‖ ^ 2 :=
  (EuclideanSpace.norm_sq_eq x).symm

omit [DecidableEq ι] in
theorem probability_mem (p : ι) {x : State ι} (hx : ‖x‖ = 1) :
    probability p x ∈ Icc (0 : ℝ) 1 := by
  have h : ‖x p‖ ≤ 1 := (PiLp.norm_apply_le x p).trans hx.le
  exact ⟨sq_nonneg _, by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2⟩

/-- Orthogonal projection onto the coordinate p. -/
def effect (p : ι) : State ι →L[ℂ] State ι := (EuclideanSpace.proj p).smulRight (ket p)

theorem effect_apply (p : ι) (x : State ι) : effect p x = x p • ket p := rfl

theorem effect_idempotent (p : ι) : effect p * effect p = effect p := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.mul_apply, effect_apply p x, map_smul, effect_apply, ket_apply,
    if_pos rfl, one_smul]

theorem inner_effect (p : ι) (x y : State ι) : ⟪x, effect p y⟫_ℂ = y p * conj (x p) := by
  rw [effect_apply, inner_smul_right, ← inner_conj_symm (𝕜 := ℂ) x (ket p), inner_ket]

theorem effect_symmetric (p : ι) (x y : State ι) :
    ⟪x, effect p y⟫_ℂ = ⟪effect p x, y⟫_ℂ := by
  rw [inner_effect, effect_apply, inner_smul_left, inner_ket, mul_comm]

theorem probability_effect (p : ι) (x : State ι) :
    ⟪x, effect p x⟫_ℂ = (probability p x : ℂ) := by
  rw [inner_effect, Complex.mul_conj', probability, Complex.ofReal_pow]

/-- The probabilities are the diagonal weights of a single complete measurement. -/
theorem effect_sum : ∑ p : ι, effect p = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  ext i
  rw [← inner_ket i ((∑ p : ι, effect p) x), ContinuousLinearMap.sum_apply, inner_sum]
  simp [inner_effect, ket_apply]

namespace Window
variable (W : Window H J) (κ : ℝ)

/-- A slice operator at time t as an operator on the entire constraint kernel. -/
def observable (ht : t ∈ J) (A : State ι →L[ℂ] State ι) :
    W.Physical κ →L[ℂ] W.Physical κ :=
  (W.eval κ ht).symm.toLinearIsometry.toContinuousLinearMap.comp
    (A.comp (W.eval κ ht).toLinearIsometry.toContinuousLinearMap)

theorem eval_observable (ht : t ∈ J) (A : State ι →L[ℂ] State ι) (f : W.Physical κ) :
    W.eval κ ht (W.observable κ ht A f) = A (f t) :=
  (W.eval κ ht).apply_symm_apply _

theorem inner_observable (ht : t ∈ J) (A : State ι →L[ℂ] State ι) (f g : W.Physical κ) :
    ⟪f, W.observable κ ht A g⟫_ℂ = ⟪f t, A (g t)⟫_ℂ := by
  rw [← (W.eval κ ht).inner_map_map, W.eval_observable]
  rfl

theorem observable_effect (ht : t ∈ J) (p : ι) (f : W.Physical κ) :
    ⟪f, W.observable κ ht (effect p) f⟫_ℂ = (probability p (f t) : ℂ) := by
  rw [W.inner_observable, probability_effect]

/-- The pullback of A from t to s in ordinary slice coordinates. -/
def heisenberg (A : State ι →L[ℂ] State ι) (t s : ℝ) : State ι →L[ℂ] State ι :=
  W.op κ s t * A * W.op κ t s

theorem heisenberg_eval (hs : s ∈ J) (ht : t ∈ J) (A : State ι →L[ℂ] State ι)
    (f : W.Physical κ) :
    W.heisenberg κ A t s (f s) = W.eval κ hs (W.observable κ ht A f) := by
  rw [heisenberg, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    op_apply, op_apply, W.U_eval κ hs ht, W.U_apply κ ht hs]
  rfl

theorem inner_heisenberg (hs : s ∈ J) (ht : t ∈ J) (A : State ι →L[ℂ] State ι)
    (x y : State ι) :
    ⟪x, W.heisenberg κ A t s y⟫_ℂ = ⟪W.U κ t s x, A (W.U κ t s y)⟫_ℂ :=
  W.U_adjoint κ ht hs _ _

/-- Operator-norm Heisenberg equation for any fixed A. -/
theorem heisenberg_hasDerivAt (hs : s ∈ J) (ht : t ∈ J) (A : State ι →L[ℂ] State ι) :
    HasDerivAt (fun u => W.heisenberg κ A u s)
      (W.heisenberg κ (A * generator κ (H t) - generator κ (H t) * A) t s) t := by
  have h := ((W.op_source_hasDerivAt κ ht hs).mul (hasDerivAt_const t A)).mul
    (W.op_hasDerivAt κ hs ht)
  refine h.congr_deriv ?_
  simp only [heisenberg, Pi.mul_apply, mul_zero, add_zero, mul_sub, sub_mul, mul_assoc]
  rw [sub_eq_add_neg, add_comm]
  rfl

theorem probabilities (hs : s ∈ J) (ht : t ∈ J) {x : State ι} (hx : ‖x‖ = 1) :
    (∀ p, probability p (W.U κ t s x) ∈ Icc (0 : ℝ) 1) ∧
    ∑ p, probability p (W.U κ t s x) = 1 := by
  have hn : ‖W.U κ t s x‖ = 1 := by
    rw [W.norm_eq (W.solves κ hs x) hs ht, W.U_self κ hs, hx]
  exact ⟨fun p => probability_mem p hn, by rw [probability_sum, hn, one_pow]⟩

theorem probability_C1 (hs : s ∈ J) (x : State ι) (p : ι) :
    ContDiffOn ℝ 1 (fun u => probability p (W.U κ u s x)) J := by
  have h : ContDiffOn ℝ 1 (fun u => W.U κ u s x) J :=
    (W.joint_C1 κ).comp (contDiffOn_id.prodMk (contDiffOn_const (c := (s, x))))
      (fun _ hu => ⟨hu, hs, mem_univ _⟩)
  let P := (EuclideanSpace.proj (𝕜 := ℂ) p).restrictScalars ℝ
  exact (P.contDiff.comp_contDiffOn h).norm_sq ℂ

/-- Instantaneous probability current for a fixed preparation and projection. -/
theorem probability_hasDerivAt (hs : s ∈ J) (ht : t ∈ J) (x : State ι) (p : ι) :
    HasDerivAt (fun u => probability p (W.U κ u s x))
      (2 * κ * (hamiltonian (H t) (W.U κ t s x) p * conj (W.U κ t s x p)).im) t := by
  refine (W.coordinate κ hs ht x p).norm_sq.congr_deriv ?_
  rw [Complex.inner, hamiltonian_apply, mul_assoc, mul_assoc]
  simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, Complex.im_ofReal_mul]
  ring

theorem probability_initial (hs : s ∈ J) (x : State ι) (p : ι) :
    HasDerivAt (fun u => probability p (W.U κ u s x))
      (2 * κ * (hamiltonian (H s) x p * conj (x p)).im) s := by
  have h := W.probability_hasDerivAt κ hs hs x p
  rwa [W.U_self κ hs x] at h

/-- A basis input has a first-order transition *amplitude*. -/
theorem transition_hasDerivAt (hs : s ∈ J) (p q : ι) :
    HasDerivAt (fun u => W.U κ u s (ket q) p) (-Complex.I * (κ : ℂ) * H s p q) s := by
  have h := hasDerivAt_coordinates.mp (W.hasDerivAt κ hs hs (ket q)) p
  rwa [W.U_self κ hs, generator_ket] at h

/-- Basis populations themselves have zero initial slope, including survival. -/
theorem transition_probability_hasDerivAt (hs : s ∈ J) (p q : ι) :
    HasDerivAt (fun u => probability p (W.U κ u s (ket q))) 0 s := by
  refine (W.probability_initial κ hs (ket q) p).congr_deriv ?_
  rw [hamiltonian_ket, ket_apply]
  split
  · next he =>
    subst q
    simp [Complex.conj_eq_iff_im.mp (W.hermitian s hs p p).symm]
  · simp

end Window
#print axioms effect_sum
#print axioms Window.observable_effect
#print axioms Window.heisenberg_hasDerivAt
#print axioms Window.probabilities
#print axioms Window.probability_hasDerivAt
#print axioms Window.transition_probability_hasDerivAt
end ADM.Quantum.ScaleQuantum
