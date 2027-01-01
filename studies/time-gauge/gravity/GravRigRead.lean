import GravRigFlow

/-! # Gauge-invariant readings on the added physical quotient -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rig
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae weight amp amp_pos law_integrable law_integral)
open Conditional
open Gowdy.History
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2360

/-- The quotient uses the averaged inner product. -/
abbrev Physical (k : ℝ) := (dynamics k).Reduced

variable (k : ℝ)

def read (τ : ℝ) : Physical k ≃ₗᵢ[ℂ] Weighted := (dynamics k).read ((3/2)*τ)

theorem read_apply (τ : ℝ) (x : Physical k) :
    read k τ x = rotate (k*τ) ((dynamics k).identify x) := by
  rw [read,Dynamics.read_apply]
  change rotate (k * (((3/2)*τ-0)/(3/2))) _ = _
  rw [sub_zero,mul_div_cancel_left₀ _ (by norm_num : (3/2:ℝ) ≠ 0)]
  rfl

theorem transport (τ σ : ℝ) (x : Physical k) :
    rotate (k*(σ-τ)) (read k τ x) = read k σ x := by
  rw [read_apply,read_apply,rotate_add,mul_sub,sub_add_cancel]

theorem all_readings (ψ : ℝ → Weighted)
    (h : ∀ τ σ, rotate (k*(σ-τ)) (ψ τ) = ψ σ) :
    ∃! x : Physical k, ∀ τ, read k τ x = ψ τ := by
  refine ⟨(read k 0).symm (ψ 0),?_,?_⟩
  · intro τ
    rw [← transport k 0 τ,LinearIsometryEquiv.apply_symm_apply,h]
  · intro x hx
    exact (read k 0).injective ((hx 0).trans ((read k 0).apply_symm_apply _).symm)

theorem read_derivative (x : Physical k) {w : Weighted}
    (h : Energy k ((dynamics k).identify x) w) (τ : ℝ) :
    HasDerivAt (fun s => read k s x) ((-Complex.I) • rotate (k*τ) w) τ := by
  simp_rw [read_apply]
  exact strong_derivative h _

theorem read_energy (τ : ℝ) (x : Physical k) {w : Weighted}
    (h : Energy k ((dynamics k).identify x) w) :
    Energy k (read k τ x) (rotate (k*τ) w) := by
  rw [read_apply]
  exact h.rotate _

/-- Lift to the original joint Hilbert space by the logarithmic chart.
It preserves the L¹ ∩ L² history domain, without any assumption of
polynomial preservation by arbitrary bounded operators. -/
def lifted (τ : ℝ) (B : Weighted →L[ℂ] Weighted) : Space →L[ℂ] Space :=
  chart.symm.toLinearIsometry.toContinuousLinearMap.comp
    (((dynamics k).lifted ((3/2)*τ) B).comp chart.toLinearIsometry.toContinuousLinearMap)

theorem chart_lifted (τ : ℝ) (B : Weighted →L[ℂ] Weighted) (v : Space) :
    chart (lifted k τ B v) = (dynamics k).lifted ((3/2)*τ) B (chart v) :=
  chart.apply_symm_apply ((dynamics k).lifted ((3/2)*τ) B (chart v))

theorem lifted_commutes (τ : ℝ) (B : Weighted →L[ℂ] Weighted) (a : ℝ) (v : Space) :
    lifted k τ B (action k a v) = action k a (lifted k τ B v) := by
  apply chart.injective
  rw [chart_lifted,chart_action,chart_action,chart_lifted,Dynamics.lifted_commutes]

theorem measured_average (u : Interaction) (r : Stationary.Critical u)
    (p q : GravStationary.Test u) (τ : ℝ) (B : Weighted →L[ℂ] Weighted) :
    (∫ a : ℝ, ⟪packet u r p,action k a (lifted k τ B (packet u r q))⟫_ℂ) =
      ⟪rotate (k*τ) (eta u r k p), B (rotate (k*τ) (eta u r k q))⟫_ℂ := by
  have e := (dynamics k).measured_average ((3/2)*τ) B (test u r p) (test u r q)
  change _ = ⟪read k τ _,B (read k τ _)⟫_ℂ at e
  rw [read_apply,read_apply] at e
  refine Eq.trans ?_ e
  apply integral_congr_ae
  filter_upwards with a
  rw [← chart.inner_map_map,chart_action,chart_lifted,test_val,test_val]

def detector (τ b : ℝ) : Physical k →L[ℂ] Physical k :=
  (dynamics k).observable ((3/2)*τ) (reference b)

theorem detector_read (τ b : ℝ) (x : Physical k) :
    read k τ (detector k τ b x) = reference b (read k τ x) :=
  (dynamics k).read_observable _ _ _

theorem detector_idem (τ b : ℝ) (x : Physical k) :
    detector k τ b (detector k τ b x) = detector k τ b x := by
  apply (read k τ).injective
  rw [detector_read,detector_read,reference_idem]

theorem detector_symmetric (τ b : ℝ) (x y : Physical k) :
    ⟪detector k τ b x,y⟫_ℂ = ⟪x,detector k τ b y⟫_ℂ := by
  rw [← (read k τ).inner_map_map,← (read k τ).inner_map_map x (detector k τ b y),
    detector_read,detector_read,reference_symmetric]

/-- Unit gravitational amplitude at zero clock. This need not be the
class of the averaged constant test. -/
def flat : Physical k := (dynamics k).identify.symm (WJ 1)

theorem flat_read (τ : ℝ) : read k τ (flat k) = ray (k*τ) := by
  rw [read_apply,flat,LinearIsometryEquiv.apply_symm_apply,ray]

theorem flat_norm : ‖flat k‖ = 1 := by
  rw [← (read k 0).norm_map,flat_read,ray_norm]

theorem flat_born (τ b : ℝ) : ‖detector k τ b (flat k)‖^2 = response b (k*τ) := by
  rw [← (read k τ).norm_map,detector_read,flat_read,born]

theorem signed_readout (τ : ℝ) :
    decode (‖detector k τ 0 (flat k)‖^2) (‖detector k τ 1 (flat k)‖^2) = k*τ := by
  rw [flat_born,flat_born,decode_exact]

#print axioms all_readings
#print axioms read_derivative
#print axioms lifted_commutes
#print axioms measured_average
#print axioms detector_symmetric
#print axioms signed_readout
end ADM.Quantum.GravJoint.Rig
