import LapseFirstMinor

/-! # Uniform bounds on the test and the derivative remainder -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {l m : R} (P : Patch l m)

theorem residual_bound (i : Fin 3) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, Uniform (residualC P i n) B ∧ Uniform (residualS P i n) B := by
  obtain ⟨w,hw,h₁⟩ := uniform P.w
  obtain ⟨v,hv,h₂⟩ := uniform (speed (rotor P.b) i)
  obtain ⟨d,hd,h₃⟩ := uniform (chart.d i P.w)
  refine ⟨d*(1+1)+v*w,by positivity,fun n => ⟨fun x => ?_,fun x => ?_⟩⟩
  · rw [residualC,map_add,map_mul,map_mul,map_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (h₃ x)
      ((abs_add_le _ _).trans (add_le_add (co_bound _ _ _) (co_bound _ _ _)))
      (abs_nonneg _) hd)
      (mul_le_mul (h₂ x) (bound_S P h₁ n x) (abs_nonneg _) hv)
  · rw [residualS,map_sub,map_mul,map_mul,map_add]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (h₃ x)
      ((abs_add_le _ _).trans (add_le_add (si_bound _ _ _) (si_bound _ _ _)))
      (abs_nonneg _) hd)
      (mul_le_mul (h₂ x) (bound_C P h₁ n x) (abs_nonneg _) hv)

def aggregate (A : R →ₗ[ℝ] ℝ) (N : ℕ) := pairSum (probe P A) N

theorem value_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : R →ₗ[ℝ] ℝ), (∀ p, A p ^ 2 ≤ avg (p*p)) →
      ∀ N, Uniform (aggregate P A N) (N*C) := by
  obtain ⟨w,hw,h₁⟩ := uniform P.w
  have := P.K_nn
  refine ⟨2*(2*(2*P.K+2)*(w+w)),by positivity,fun A ha N x => ?_⟩
  rw [aggregate,map_pair]
  simp only [probe,cross,map_smul,map_sub,smul_eq_mul]
  refine minor P ha (by positivity : 0 ≤ w+w) _ _ (fun n => ?_) (fun n => ?_) N
  · rw [cx,map_add]
    exact (abs_add_le _ _).trans (add_le_add (bound_C P h₁ _ x) (bound_C P h₁ _ x))
  · rw [sx,map_add]
    exact (abs_add_le _ _).trans (add_le_add (bound_S P h₁ _ x) (bound_S P h₁ _ x))

theorem rest_bound (i : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : R →ₗ[ℝ] ℝ), (∀ p, A p ^ 2 ≤ avg (p*p)) →
      ∀ N x, |pairSum (fun n => eval x (rest P A i n)) N| ≤ N*C := by
  obtain ⟨b,hb,h₁⟩ := residual_bound P i
  have := P.K_nn
  refine ⟨2*(2*(2*P.K+2)*b),by positivity,fun A ha N x => ?_⟩
  simp only [rest,map_smul,map_sub,smul_eq_mul]
  exact minor P ha hb _ _ (fun n => (h₁ n).1 x) (fun n => (h₁ n).2 x) N

#print axioms residual_bound
#print axioms value_bound
#print axioms rest_bound

end ADM.LapseShell.First
