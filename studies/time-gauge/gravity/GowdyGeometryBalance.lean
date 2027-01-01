import GowdyGeometryCurrent
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Path independence of the two constraint integrals

Integrate ∂ₜΠ = ∂ₓE on a compact rectangle inside t > 0.
Both orientations of both coordinate intervals are allowed.
-/

noncomputable section
namespace ADM.Gowdy
open MeasureTheory Set Filter
open scoped Interval Topology
set_option maxHeartbeats 720000

def Solves (φ : Field) : Prop := ∀ p : ℝ × ℝ, 0 < p.1 → wave φ p = 0

variable {s t : ℝ} {φ : Field}

private theorem swap_ordered {F : Field} (h : ContinuousOn F halfPlane)
    (hs : 0 < s) (ht : 0 < t) (a b : ℝ) (hab : a ≤ b) :
    (∫ x in a..b, ∫ u in s..t, F (u,x)) = ∫ u in s..t, ∫ x in a..b, F (u,x) := by
  have hi : Integrable (Function.uncurry fun u x => F (u,x))
      ((volume.restrict (Ι s t)).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict]
    have hc : IntegrableOn F (uIcc s t ×ˢ Icc a b) (volume.prod volume) :=
      (h.mono (fun _ hz => time_pos hs ht hz.1)).integrableOn_compact
        (isCompact_uIcc.prod isCompact_Icc)
    exact hc.mono_set (Set.prod_mono uIoc_subset_uIcc Ioc_subset_Icc_self)
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (intervalIntegral_integral_swap (f := fun u x => F (u,x)) hi).symm

theorem halfPlane_swap {F : Field} (h : ContinuousOn F halfPlane)
    (hs : 0 < s) (ht : 0 < t) (a b : ℝ) :
    (∫ x in a..b, ∫ u in s..t, F (u,x)) = ∫ u in s..t, ∫ x in a..b, F (u,x) := by
  rcases le_total a b with hab | hba
  · exact swap_ordered h hs ht a b hab
  · have e (u : ℝ) : (∫ x in a..b, F (u,x)) = -∫ x in b..a, F (u,x) :=
      intervalIntegral.integral_symm b a
    simp_rw [e]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm b a,
      swap_ordered h hs ht b a hba]

theorem balance (hφ : Smooth2 φ) (hw : Solves φ) (hs : 0 < s) (ht : 0 < t) (a b : ℝ) :
    (∫ x in a..b, flux φ (t,x)) - (∫ x in a..b, flux φ (s,x)) =
      ∫ u in s..t, energy φ (u,b) - energy φ (u,a) := by
  have hc := hφ.energy_smooth.dx_cont
  rw [← intervalIntegral.integral_sub ((flux_continuous hφ.regular ht).intervalIntegrable _ _)
    ((flux_continuous hφ.regular hs).intervalIntegrable _ _)]
  calc
    _ = ∫ x in a..b, ∫ u in s..t, dx (energy φ) (u,x) := by
      apply intervalIntegral.integral_congr
      intro x _
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => flux φ (u,x))
        (fun u hu => ?_) (time_integrable hc hs ht x)
      have hp := time_pos hs ht hu
      have e := flux_energy hφ.regular (u,x) hp
      rw [hw (u,x) hp, mul_zero, sub_eq_zero] at e
      rw [← e]
      exact hφ.flux_smooth.t (u,x) hp
    _ = ∫ u in s..t, ∫ x in a..b, dx (energy φ) (u,x) := halfPlane_swap hc hs ht a b
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hp := time_pos hs ht hu
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => energy φ (u,x))
        (fun x _ => hφ.energy_smooth.x (u,x) hp) ((space_cont hc hp).intervalIntegrable _ _)

/-- No metric reconstruction or vanishing momentum is assumed. -/
theorem charge_conserved (hφ : Smooth2 φ) (hw : Solves φ) (hf : Periodic φ)
    (hs : 0 < s) (ht : 0 < t) : charge φ t = charge φ s := by
  apply sub_eq_zero.mp
  rw [charge, charge, balance hφ hw hs ht]
  calc
    _ = ∫ _ in s..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      apply sub_eq_zero.mpr
      simpa using hf.energy_eq hφ.regular u (time_pos hs ht hu) 0
    _ = 0 := by simp

/-- Fix γ(s,0) = c, integrate along the spatial side first and the time side second. -/
def reconstruct (φ : Field) (c s : ℝ) (p : ℝ × ℝ) : ℝ :=
  c + (∫ u in s..p.1, energy φ (u,p.2)) + ∫ y in 0..p.2, flux φ (s,y)

theorem reconstruct_base (φ : Field) (c s : ℝ) : reconstruct φ c s (s,0) = c := by
  simp [reconstruct]

theorem path_independent (hφ : Smooth2 φ) (hw : Solves φ) (hs : 0 < s) (ht : 0 < t)
    (c x : ℝ) : reconstruct φ c s (t,x) =
      c + (∫ u in s..t, energy φ (u,0)) + ∫ y in 0..x, flux φ (t,y) := by
  have h := balance hφ hw hs ht 0 x
  rw [intervalIntegral.integral_sub (time_integrable hφ.energy_smooth.cont hs ht x)
    (time_integrable hφ.energy_smooth.cont hs ht 0)] at h
  simp only [reconstruct]
  linarith

#print axioms balance
#print axioms charge_conserved
#print axioms reconstruct_base
#print axioms path_independent

end ADM.Gowdy
