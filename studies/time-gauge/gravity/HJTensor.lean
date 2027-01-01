import HJTensorHessian

/-!
# Real plus and cross polarizations in the full ADM Hessian

The wave vector is along the first coordinate. Independent real
coefficients control the traceless diagonal and symmetric off-diagonal
parts on the transverse two-plane.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

private theorem mode_transverse (k : ℕ) {i : I} (hi : i ≠ 0) : chart.d i (mode k) = 0 := by
  apply eval_ext
  intro x
  have h := hasDerivAt_axis i (mode k) x 0
  simp only [zero_smul, add_zero] at h
  have e (t : ℝ) : eval (x + t • axis i) (mode k) = eval x (mode k) := by
    simp [mode_eval, axis, hi]
  simp_rw [e] at h
  rw [map_zero]
  exact h.unique (hasDerivAt_const _ _)

/-- Upgrade the integrated mode identity to an equality of smooth fields. -/
theorem mode_laplacian (k : ℕ) :
    ∑ i, chart.d i (chart.d i (mode k)) = -((k : ℝ)^2) • mode k := by
  have e (f : R) : avg (f * (∑ i, chart.d i (chart.d i (mode k)))) =
      -avg (dot (grad chart f) (grad chart (mode k))) := by
    rw [Finset.mul_sum, map_sum, dot, map_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h := stokes i (f * chart.d i (mode k))
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
      mul_comm (chart.d i (mode k))] at h
    exact eq_neg_of_add_eq_zero_left h
  apply sub_eq_zero.mp
  apply avg_square
  rw [mul_sub, map_sub, e, mode_energy, mul_smul_comm, map_smul, smul_eq_mul, neg_mul,
    mul_comm (mode k), sub_self]

private def amplitudes (a b : ℝ) : Tensor ℝ :=
  ![![0,0,0], ![0,a,b], ![0,b,-a]]

def polarization (k : ℕ) (a b : ℝ) : Tensor R :=
  fun i j => amplitudes a b i j • mode k

def polarizedMode (k : ℕ) (a b : ℝ) : Fields J := pack (polarization k a b, 0)

def tensorMode (k : ℕ) : Fields J := polarizedMode k 1 0

theorem polarization_sym (k : ℕ) (a b : ℝ) : Sym (polarization k a b) := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem polarization_trace (k : ℕ) (a b : ℝ) : pair delta (polarization k a b) = 0 := by
  simp [pair_delta, diag, Fin.sum_univ_three, polarization, amplitudes]

theorem polarization_div (k : ℕ) (a b : ℝ) : divT chart (polarization k a b) = 0 := by
  funext i
  simp only [divT, Fin.sum_univ_three, polarization, Derivation.map_smul,
    mode_transverse k (by decide : (1:I) ≠ 0), mode_transverse k (by decide : (2:I) ≠ 0),
    smul_zero, add_zero]
  fin_cases i <;> simp [amplitudes]

theorem polarization_laplacian (k : ℕ) (a b : ℝ) (i j : I) :
    ∑ l, chart.d l (chart.d l (polarization k a b i j)) =
      -((k : ℝ)^2) • polarization k a b i j := by
  simp only [polarization, Derivation.map_smul, ← Finset.smul_sum, mode_laplacian k]
  exact smul_comm _ _ _

/-- The two transverse amplitudes can be recovered independently. -/
theorem polarizedMode_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (fun c : ℝ × ℝ => polarizedMode k c.1 c.2) := by
  intro a b e
  have inj := smul_left_injective ℝ (mode_ne_zero hk)
  exact Prod.ext (inj (congrFun e (some (1,1)))) (inj (congrFun e (some (1,2))))

theorem polarizedMode_ne_zero {k : ℕ} (hk : 0 < k) {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    polarizedMode k a b ≠ 0 := by
  intro e
  have ha : a • mode k = 0 := congrFun e (some (1,1))
  have hb : b • mode k = 0 := congrFun e (some (1,2))
  rcases h with h | h
  · exact (smul_ne_zero h (mode_ne_zero hk)) ha
  · exact (smul_ne_zero h (mode_ne_zero hk)) hb

theorem kernel_polarizedMode (k : ℕ) (a b : ℝ) :
    (kernel 1).A (flat 0) (polarizedMode k a b) = polarizedMode k a b :=
  kernel_traceless (polarization_trace k a b)

theorem U_hess_polarized (k : ℕ) (a b : ℝ) :
    region.hess (flat 0) (U 1) (polarizedMode k a b) =
      ((k : ℝ)^2/2) • polarizedMode k a b :=
  U_hess_transverse (polarization_sym k a b) (polarization_trace k a b)
    (polarization_div k a b) (polarization_laplacian k a b)

theorem tensorMode_sym (k : ℕ) : Sym (unpack (tensorMode k)).1 :=
  polarization_sym k 1 0

theorem tensorMode_trace (k : ℕ) : pair delta (unpack (tensorMode k)).1 = 0 :=
  polarization_trace k 1 0

theorem tensorMode_div (k : ℕ) : divT chart (unpack (tensorMode k)).1 = 0 :=
  polarization_div k 1 0

theorem tensorMode_ne_zero {k : ℕ} (hk : 0 < k) : tensorMode k ≠ 0 :=
  polarizedMode_ne_zero hk (Or.inl one_ne_zero)

theorem kernel_tensorMode (k : ℕ) :
    (kernel 1).A (flat 0) (tensorMode k) = tensorMode k :=
  kernel_polarizedMode k 1 0

theorem U_hess_tensor (k : ℕ) :
    region.hess (flat 0) (U 1) (tensorMode k) = ((k : ℝ)^2/2) • tensorMode k :=
  U_hess_polarized k 1 0

#print axioms mode_laplacian
#print axioms polarization_sym
#print axioms polarization_trace
#print axioms polarization_div
#print axioms polarization_laplacian
#print axioms polarizedMode_injective
#print axioms polarizedMode_ne_zero
#print axioms kernel_polarizedMode
#print axioms U_hess_polarized
#print axioms tensorMode_sym
#print axioms tensorMode_trace
#print axioms tensorMode_div
#print axioms tensorMode_ne_zero
#print axioms kernel_tensorMode
#print axioms U_hess_tensor
end ADM.Quantum.HJ
