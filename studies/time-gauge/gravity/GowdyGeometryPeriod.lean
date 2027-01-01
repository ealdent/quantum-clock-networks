import GowdyGeometryRegular
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The global momentum condition on the spatial circle

The two local constraints determine the jump of γ around the circle.
For a periodic φ this jump is constant in space and time. The result
uses only coordinate regularity, without assuming that γ is periodic.
-/

noncomputable section
namespace ADM.Gowdy
open MeasureTheory Set Filter
open scoped Topology Interval
set_option maxHeartbeats 700000

def Periodic (f : Field) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ x : ℝ, f (t,x + 2*Real.pi) = f (t,x)

def charge (φ : Field) (t : ℝ) : ℝ :=
  ∫ x in 0..2*Real.pi, flux φ (t,x)

variable {φ γ : Field} {s t : ℝ}

theorem Periodic.time (hf : Periodic φ) : Periodic (dt φ) := by
  intro t ht x
  have h : (fun u => φ (u,x+2*Real.pi)) =ᶠ[𝓝 t] fun u => φ (u,x) := by
    filter_upwards [lt_mem_nhds ht] with u hu
    exact hf u hu x
  exact h.deriv_eq

theorem Periodic.space (hf : Periodic φ) (hφ : Regular φ) : Periodic (dx φ) := by
  intro t ht x
  have h : HasDerivAt (fun y => φ (t,y+2*Real.pi)) (dx φ (t,x+2*Real.pi) * 1) x :=
    (hφ.x (t,x+2*Real.pi) ht).comp (h₂ := fun y => φ (t,y)) x ((hasDerivAt_id' x).add_const (2*Real.pi))
  rw [mul_one] at h
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun y => (hf t ht y).symm)).unique
    (hφ.x (t,x) ht)

theorem Periodic.energy_eq (hf : Periodic φ) (hφ : Regular φ) : Periodic (energy φ) := by
  intro t ht x
  simp only [energy, hf.time t ht x, hf.space hφ t ht x]

theorem Periodic.flux_eq (hf : Periodic φ) (hφ : Regular φ) : Periodic (flux φ) := by
  intro t ht x
  simp only [flux, hf.time t ht x, hf.space hφ t ht x]

theorem flux_continuous (hφ : Regular φ) (ht : 0 < t) :
    Continuous fun x => flux φ (t,x) :=
  continuous_iff_continuousAt.mpr fun x =>
    (continuousAt_const.mul (hφ.xt (t,x) ht).continuousAt).mul (hφ.xx (t,x) ht).continuousAt

theorem charge_eq (hφ : Regular φ) (hγ : Regular γ) (h : Reduced φ γ) (ht : 0 < t) :
    charge φ t = γ (t,2*Real.pi) - γ (t,0) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => γ (t,x))
    (fun x _ => ?_) ((flux_continuous hφ ht).intervalIntegrable _ _)
  rw [← (h (t,x) ht).2.2]
  exact hγ.x (t,x) ht

theorem time_pos {u : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : u ∈ uIcc s t) : 0 < u :=
  lt_of_lt_of_le (lt_min hs ht) hu.1

private theorem zero_jump {f : ℝ → ℝ}
    (h : ∀ u ∈ uIcc s t, HasDerivAt f 0 u) : f t = f s := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0 : ℝ))
    h intervalIntegrable_const
  simpa [sub_eq_zero] using hi.symm

theorem jump_eq_charge (hφ : Regular φ) (hγ : Regular γ) (h : Reduced φ γ)
    (hf : Periodic φ) (ht : 0 < t) (x : ℝ) :
    γ (t,x+2*Real.pi) - γ (t,x) = charge φ t := by
  rw [charge_eq hφ hγ h ht]
  let f := fun y : ℝ => γ (t,y+2*Real.pi) - γ (t,y)
  suffices f x = f 0 by simpa [f] using this
  apply zero_jump
  intro y _
  have d : HasDerivAt (fun a => γ (t,a+2*Real.pi)) (dx γ (t,y+2*Real.pi) * 1) y :=
    (hγ.x (t,y+2*Real.pi) ht).comp (h₂ := fun a => γ (t,a)) y ((hasDerivAt_id' y).add_const (2*Real.pi))
  have e := d.sub (hγ.x (t,y) ht)
  rw [mul_one, (h (t,y+2*Real.pi) ht).2.2, (h (t,y) ht).2.2, hf.flux_eq hφ t ht y, sub_self] at e
  exact e

theorem charge_conserved_of_reduced (hφ : Regular φ) (hγ : Regular γ) (h : Reduced φ γ)
    (hf : Periodic φ) (hs : 0 < s) (ht : 0 < t) : charge φ t = charge φ s := by
  rw [charge_eq hφ hγ h ht, charge_eq hφ hγ h hs]
  apply zero_jump (f := fun u => γ (u,2*Real.pi) - γ (u,0))
  intro u hu
  have hp := time_pos hs ht hu
  have e := (hγ.t (u,2*Real.pi) hp).sub (hγ.t (u,0) hp)
  have d : energy φ (u,2*Real.pi) = energy φ (u,0) := by
    simpa using hf.energy_eq hφ u hp 0
  rw [(h (u,2*Real.pi) hp).2.1, (h (u,0) hp).2.1, d, sub_self] at e
  exact e

theorem periodic_iff_charge (hφ : Regular φ) (hγ : Regular γ) (h : Reduced φ γ)
    (hf : Periodic φ) (hs : 0 < s) : Periodic γ ↔ charge φ s = 0 := by
  constructor
  · intro hper
    rw [charge_eq hφ hγ h hs, sub_eq_zero]
    simpa using hper s hs 0
  · intro hz t ht x
    apply sub_eq_zero.mp
    rw [jump_eq_charge hφ hγ h hf ht, charge_conserved_of_reduced hφ hγ h hf hs ht, hz]

#print axioms Periodic.time
#print axioms Periodic.space
#print axioms Periodic.energy_eq
#print axioms Periodic.flux_eq
#print axioms charge_eq
#print axioms jump_eq_charge
#print axioms charge_conserved_of_reduced
#print axioms periodic_iff_charge

end ADM.Gowdy
