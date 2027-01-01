import GowdySpectrumMeasure

/-!
# Spectral integration and the graph

The second-moment condition uses genuine Lebesgue integrability.
The projected operator equals the scalar reading on each single-event
range, and general states in the domain have the prescribed moments.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*}

open MeasureTheory
open Coordinates

namespace Diagonal
variable {T : LinearPMap ℂ E E} {b : HilbertBasis ι ℂ E} {eig : ι → ℝ}
  (h : Diagonal T b eig)
include h

theorem projection_graph [CompleteSpace E] (S : Set ℝ) {x y : E} (hxy : (x,y) ∈ T.graph) :
    (spectral b eig S x,spectral b eig S y) ∈ T.graph := by
  rw [h.graph]
  intro i
  rw [spectral,band_coeff,band_coeff]
  by_cases hi : eig i ∈ S <;> simp [hi,(h.graph _ _).mp hxy i]

theorem at_reading [CompleteSpace E] (r : ℝ) (x : E) :
    (x,(r:ℂ) • x) ∈ T.graph ↔ spectral b eig {r} x = x := by
  rw [h.graph]
  constructor
  · intro e
    apply Coordinates.ext b
    intro i
    rw [spectral,band_coeff]
    by_cases hi : eig i = r
    · simp [hi]
    · have he := e i
      rw [inner_smul_right] at he
      have hz := (mul_eq_mul_right_iff.mp he).resolve_left (Complex.ofReal_injective.ne (Ne.symm hi))
      simp [hi,hz]
  · intro e i
    rw [inner_smul_right]
    have hi := congrArg (fun y => ⟪b i,y⟫_ℂ) e
    dsimp only [spectral] at hi
    rw [band_coeff] at hi
    by_cases he : eig i = r
    · rw [he]
    · simp [he] at hi
      rw [←hi,mul_zero,mul_zero]

theorem square_domain [CompleteSpace E] (x : E) :
    x ∈ T.domain ↔ Integrable (fun r : ℝ => r^2) (law b eig x) := by
  rw [h.domain,Coordinates.integrable_iff _ _ _ (by fun_prop)]
  simp only [norm_mul,Complex.norm_real,mul_pow,norm_pow,mul_comm]

theorem mean_sum {x y : E} (hxy : (x,y) ∈ T.graph) :
    HasSum (fun i => ‖⟪b i,x⟫_ℂ‖^2 * eig i) (⟪x,y⟫_ℂ).re := by
  have he := (b.hasSum_inner_mul_inner x y).mapL Complex.reCLM
  refine he.congr_fun fun i => ?_
  rw [(h.graph _ _).mp hxy i,←inner_conj_symm x (b i),mul_comm (eig i:ℂ),
    ←mul_assoc,Complex.conj_mul',←Complex.ofReal_pow,←Complex.ofReal_mul]
  rfl

theorem expectation {x y : E} (hxy : (x,y) ∈ T.graph) :
    Integrable (fun r : ℝ => r) (law b eig x) ∧
    (∫ r, r ∂law b eig x) = (⟪x,y⟫_ℂ).re := by
  have he := h.mean_sum hxy
  have ha : Summable (fun i => ‖⟪b i,x⟫_ℂ‖^2 * ‖eig i‖) := by
    simpa only [abs_mul,abs_pow,abs_norm,Real.norm_eq_abs] using he.summable.abs
  exact ⟨(Coordinates.integrable_iff _ _ _ continuous_id').mpr ha,
    (Coordinates.integral _ _ _ continuous_id' ha).trans he.tsum_eq⟩

theorem centered {x y : E} (hxy : (x,y) ∈ T.graph) (c : ℝ) :
    Integrable (fun r : ℝ => (r-c)^2) (law b eig x) ∧
    (∫ r, (r-c)^2 ∂law b eig x) = ‖y-(c:ℂ) • x‖^2 := by
  have he : HasSum (fun i => ‖⟪b i,x⟫_ℂ‖^2 * (eig i-c)^2) (‖y-(c:ℂ) • x‖^2) := by
    refine (Coordinates.norm_sq b _).congr_fun fun i => ?_
    rw [inner_sub_right,inner_smul_right,(h.graph _ _).mp hxy i,←sub_mul,←Complex.ofReal_sub,
      norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm]
  have ha : Summable (fun i => ‖⟪b i,x⟫_ℂ‖^2 * ‖(eig i-c)^2‖) := by
    simpa only [Real.norm_eq_abs,abs_pow,sq_abs] using he.summable
  have hc : Continuous (fun r : ℝ => (r-c)^2) := by fun_prop
  exact ⟨(Coordinates.integrable_iff b eig x hc).mpr ha,
    (Coordinates.integral b eig x hc ha).trans he.tsum_eq⟩

#print axioms projection_graph
#print axioms at_reading
#print axioms square_domain
#print axioms expectation
#print axioms centered
end Diagonal
end ADM.Gowdy.Operator.Spectrum
