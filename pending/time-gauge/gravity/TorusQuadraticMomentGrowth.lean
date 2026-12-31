import TorusQuadraticMomentCommute
import TorusGravitonEdgeEnergyGrowth

/-! # A second-moment bound uniform in all Galerkin particle cutoffs -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Real (exp)
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c r t : ℝ} {A : Finset Site}
  {x y : Space} {n N d : ℕ} {μ : AllOcc}

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local instance realE : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E

private theorem weighted_rate (G : TorusUnitary.Path E) (B : E →L[ℂ] E)
    (r t : ℝ) (x : E) {C : ℝ}
    (hc : ∀ y : E, ‖B (G.H t y) - G.H t (B y)‖ ≤ C * ‖B y‖) :
    ∃ g : ℝ, HasDerivAt (fun q => ‖B (G.evolve 1 r q x)‖^2) g t ∧
      |g| ≤ (2*C) * ‖B (G.evolve 1 r t x)‖^2 := by
  let y := G.evolve 1 r t x
  let z := B y
  let f := B (G.generator 1 t y) - G.generator 1 t z
  have hf : ‖f‖ ≤ C * ‖z‖ := by
    simp only [f,z,TorusUnitary.Path.generator_apply,map_smul,← smul_sub,norm_smul,
      Complex.ofReal_one,mul_one,norm_neg,Complex.norm_I,one_mul]
    exact hc y
  have h : HasDerivAt (fun q => B (G.evolve 1 r q x)) (B (G.generator 1 t y)) t :=
    (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (G.evolve_derivative 1 r t x)
  rw [show B (G.generator 1 t y) = f + G.generator 1 t z by exact (sub_add_cancel _ _).symm] at h
  refine ⟨(⟪z,f⟫_ℂ + ⟪f,z⟫_ℂ).re,?_,?_⟩
  · have hz := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.inner ℂ h)
    have he (v : E) : (⟪v,v⟫_ℂ).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) v
    simp only [Function.comp_def,Complex.reCLM_apply,he] at hz
    apply hz.congr_deriv
    congr 1
    simp only [inner_add_left,inner_add_right,show B (G.evolve 1 r t x) = z from rfl]
    linear_combination G.generator_skew 1 t z z
  · refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    exact (add_le_add ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hf (norm_nonneg _)))
      ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hf (norm_nonneg _)))).trans_eq (by
        change _ = 2*C*‖z‖^2
        ring)
end

theorem W_rate (s c : ℝ) (A : Finset Site) (N : ℕ) (r : ℝ) (x : Space) (ht : |t| ≤ a) :
    ∃ g : ℝ, HasDerivAt (fun q => ‖W N ((corePath s c A N).evolve 1 r q x)‖^2) g t ∧
      |g| ≤ (2 * momentRate s c A a) * ‖W N ((corePath s c A N).evolve 1 r t x)‖^2 :=
  weighted_rate (corePath s c A N) (W N) r t x (W_core s c A N ht)

theorem W_time (s c : ℝ) (A : Finset Site) (N : ℕ) (hr : |r| ≤ a)
    (ht : |t| ≤ a) (x : Space) :
    ‖W N ((corePath s c A N).evolve 1 r t x)‖ ≤
      exp (momentRate s c A a * |t-r|) * ‖W N x‖ := by
  have h := Pair.Edge.gronwall_exact
    (f:=fun q => ‖W N ((corePath s c A N).evolve 1 r q x)‖^2)
    (fun _ => W_rate s c A N r x) hr ht
  simp only [TorusUnitary.Path.evolve_self] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq (exp _),← Real.exp_add,show
    momentRate s c A a * |t-r| + momentRate s c A a * |t-r| =
      2 * momentRate s c A a * |t-r| by ring]
  exact h

theorem W_growth (s c : ℝ) (A : Finset Site) (a : ℝ) :
    ∃ C > (0:ℝ), ∀ (N : ℕ) (r t : ℝ), |r| ≤ a → |t| ≤ a → ∀ x : Space,
      ‖W N ((corePath s c A N).evolve 1 r t x)‖ ≤ C * ‖W N x‖ := by
  refine ⟨exp (momentRate s c A a * (2*a)), Real.exp_pos _,fun N r t hr ht x => ?_⟩
  refine (W_time s c A N hr ht x).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  have hp : 0 ≤ momentRate s c A a := Finset.sum_nonneg (fun i _ => by positivity)
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    ((add_le_add ht hr).trans_eq (two_mul a).symm)) hp

#print axioms W_rate
#print axioms W_time
#print axioms W_growth
end ADM.Quantum.Osgood.Quadratic
