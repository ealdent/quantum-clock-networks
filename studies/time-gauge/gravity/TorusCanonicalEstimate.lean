import TorusCanonicalExperiment

/-! # State and detector error bounds without dependence on the number of active modes. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 330000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}


open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TwoPoint (between)
variable {s c a : ℝ} {u : Atlas s c}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (A : Finset Site) (β : ScaleTT.Frame) (r t : Reading a)

variable {P : End}

theorem observe_diff (P : End) (X Y : Physical) (x : ↥neutral) :
    ‖observe X P x - observe Y P x‖ ≤
      ‖P‖ * ‖X x - Y x‖ + ‖X (observe Y P x) - Y (observe Y P x)‖ := by
  let y := observe Y P x
  have hx : X (observe X P x) = P (X x) := X.apply_symm_apply _
  have hy : Y y = P (Y x) := Y.apply_symm_apply _
  rw [←dist_eq_norm,←X.isometry.dist_eq,hx]
  refine (dist_triangle _ (Y y) _).trans (add_le_add ?_ ?_)
  · rw [hy,dist_eq_norm,←map_sub]
    exact P.le_opNorm _
  rw [dist_comm,dist_eq_norm]

theorem response_diff (P : End) (X Y : Physical) (x y : ↥neutral) :
    ‖⟪y,observe X P x⟫_ℂ - ⟪y,observe Y P x⟫_ℂ‖ ≤
      ‖X y - Y y‖ * (‖P‖ * ‖x‖) + ‖y‖ * (‖P‖ * ‖X x - Y x‖) := by
  have hi (W : Physical) : ⟪y,observe W P x⟫_ℂ = ⟪W y,P (W x)⟫_ℂ := by
    rw [←W.inner_map_map y,observe_apply,LinearIsometryEquiv.apply_symm_apply]
  rw [hi,hi,←sub_add_sub_cancel _ ⟪Y y,P (X x)⟫_ℂ,←inner_sub_left,←inner_sub_right,←map_sub]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_inner_le_norm _ _).trans
    exact mul_le_mul_of_nonneg_left
      ((P.le_opNorm (X x)).trans_eq (by rw [X.norm_map])) (norm_nonneg _)
  apply (norm_inner_le_norm _ _).trans
  rw [Y.norm_map]
  exact mul_le_mul_of_nonneg_left (P.le_opNorm (X x - Y x)) (norm_nonneg _)

theorem estimate (hp : Supported A P) (x : ↥neutral) :
    ‖observe (experiment ρ w A β r t) P x - observe (beam s c r t) P x‖ ≤
      ‖P‖ * mismatch ρ w A β r t x +
        mismatch ρ w A β r t (observe (beam s c r t) P x) := by
  rw [←comparison_local ρ w A β r t hp]
  exact observe_diff P (experiment ρ w A β r t) (comparison ρ w A β r t) x

/-- In matrix elements there is no hypothesis of a compact image under P. -/
theorem response_estimate (hp : Supported A P) (x y : ↥neutral) :
    ‖⟪y,observe (experiment ρ w A β r t) P x⟫_ℂ - ⟪y,observe (beam s c r t) P x⟫_ℂ‖ ≤
      mismatch ρ w A β r t y * (‖P‖ * ‖x‖) +
      ‖y‖ * (‖P‖ * mismatch ρ w A β r t x) := by
  rw [←comparison_local ρ w A β r t hp]
  exact response_diff P (experiment ρ w A β r t) (comparison ρ w A β r t) x y

#print axioms observe_diff
#print axioms response_diff
#print axioms estimate
#print axioms response_estimate

end ADM.Quantum.Osgood.Quadratic.Canonical
