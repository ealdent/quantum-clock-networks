import TorusQuadraticMomentBoundary
import TorusQuadraticCCR

/-! # Quantitative decay of the two-sided ladder error -/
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

private theorem price_of_two_tails {C X Y q u v : ℝ}
    (hC : 0 ≤ C) (hX : 0 ≤ X) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : 2*d ≤ N)
    (hq : q ≤ C * ((N:ℝ)+1) * Real.sqrt ((N:ℝ)+1) * u * v)
    (hx : (((N-d:ℕ):ℝ)+1) * u ≤ X)
    (hy : (((N-d:ℕ):ℝ)+1) * v ≤ Y) :
    q * Real.sqrt ((N:ℝ)+1) ≤ 4 * C * X * Y := by
  have hdn : (N:ℝ) ≤ 2 * ((N-d:ℕ):ℝ) := by
    exact_mod_cast (show N ≤ 2*(N-d) by omega)
  have hl : (N:ℝ)+1 ≤ 2*(((N-d:ℕ):ℝ)+1) := by linarith only [hdn]
  have h₁ : ((N:ℝ)+1) * u ≤ 2*X := by
    linarith only [mul_le_mul_of_nonneg_right hl hu,hx]
  have h₂ : ((N:ℝ)+1) * v ≤ 2*Y := by
    linarith only [mul_le_mul_of_nonneg_right hl hv,hy]
  refine (mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)).trans ?_
  calc
    _ = C * (((N:ℝ)+1) * u) * (((N:ℝ)+1) * v) := by
      rw [show C * ((N:ℝ)+1) * Real.sqrt ((N:ℝ)+1) * u * v * Real.sqrt ((N:ℝ)+1) =
        C * ((N:ℝ)+1) * u * v * (Real.sqrt ((N:ℝ)+1))^2 by ring,
        Real.sq_sqrt (by positivity)]
      ring
    _ ≤ C * (2*X) * (2*Y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC) h₂ (by positivity) (by positivity)
    _ = _ := by ring

/-- All active modes and both signs, on arbitrary vectors with no support
assumption. The second moments enter multiplicatively. -/
theorem defect_weight (s c : ℝ) (A : Finset Site) (a : ℝ) :
    ∃ D > (0:ℝ), ∀ N : ℕ, 8 ≤ N → ∀ i ∈ A, ∀ (b : Bool) (t : ℝ), |t| ≤ a →
      ∀ x y : Space, ‖⟪x,defect s c A i b N t y⟫_ℂ‖ * Real.sqrt ((N:ℝ)+1) ≤
        D * ‖W N x‖ * ‖W N y‖ := by
  obtain ⟨C,hC,h⟩ := defect_pair_bound s c A a
  refine ⟨4*C,by positivity,fun N hn i hi b t ht x y => ?_⟩
  have hv := h i hi b N t ht x y _ _ (N-4)
    (numberTail_sub (N-4) x) (numberTail_sub (N-4) y) (by omega)
  rw [sub_sub_cancel,sub_sub_cancel] at hv
  exact price_of_two_tails (d:=4) hC.le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    hn hv (numberTail_le (Nat.sub_le N 4) x) (numberTail_le (Nat.sub_le N 4) y)

#print axioms defect_weight
end ADM.Quantum.Osgood.Quadratic
