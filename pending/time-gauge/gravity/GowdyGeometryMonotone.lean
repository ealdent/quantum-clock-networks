import GowdyGeometryRigidity

/-!
# An integrated differential inequality on the spatial circle

For any C¹ periodic flux G, the inequality ∂ₜF ≥ ∂ₓG implies
monotonicity of the integral of F. No interchange of an unproved time
derivative and an integral is used.
-/

noncomputable section
namespace ADM.Gowdy
open MeasureTheory Filter Set
open scoped Topology Interval
set_option maxHeartbeats 720000

def total (f : Field) (t a : ℝ) : ℝ := ∫ x in a..a+2*Real.pi, f (t,x)

variable {f g : Field} {s t : ℝ}

theorem total_difference (hf : Smooth1 f) (hs : 0 < s) (ht : 0 < t) (a : ℝ) :
    total f t a - total f s a = ∫ u in s..t, total (dt f) u a := by
  have hc := hf.dt_cont
  unfold total
  rw [← intervalIntegral.integral_sub ((space_cont hf.cont ht).intervalIntegrable _ _)
    ((space_cont hf.cont hs).intervalIntegrable _ _)]
  calc
    _ = ∫ x in a..a+2*Real.pi, ∫ u in s..t, dt f (u,x) := by
      apply intervalIntegral.integral_congr
      intro x _
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => f (u,x))
        (fun u hu => hf.t (u,x) (time_pos hs ht hu)) (time_integrable hc hs ht x)).symm
    _ = _ := halfPlane_swap hc hs ht a (a+2*Real.pi)

theorem total_mono (hf : Smooth1 f) (hg : Smooth1 g) (hp : Periodic g)
    (h : ∀ p : ℝ × ℝ, 0 < p.1 → dx g p ≤ dt f p)
    (hs : 0 < s) (hst : s ≤ t) (a : ℝ) : total f s a ≤ total f t a := by
  apply sub_nonneg.mp
  rw [total_difference hf hs (hs.trans_le hst)]
  refine intervalIntegral.integral_nonneg hst fun u hu => ?_
  have hv := hs.trans_le hu.1
  have e : total (dx g) u a = 0 := by
    rw [total, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => g (u,x))
      (fun x _ => hg.x (u,x) hv) ((space_cont hg.dx_cont hv).intervalIntegrable _ _),
      hp u hv a, sub_self]
  rw [← e]
  exact intervalIntegral.integral_mono_on (le_add_of_nonneg_right (by positivity))
    ((space_cont hg.dx_cont hv).intervalIntegrable _ _)
    ((space_cont hf.dt_cont hv).intervalIntegrable _ _) (fun x _ => h (u,x) hv)

theorem vanishing_density (hf : Smooth1 f) (ht : 0 < t) (h : ∀ x, 0 ≤ f (t,x))
    (a : ℝ) (he : total f t a ≤ 0) : f (t,a) = 0 := by
  by_contra hne
  have hpos := (h a).lt_of_ne (Ne.symm hne)
  have hab : a < a+2*Real.pi := lt_add_of_pos_right _ (by positivity)
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => 0) hab continuousOn_const (space_cont hf.cont ht).continuousOn
    (fun x _ => h x) ⟨a, left_mem_Icc.mpr hab.le, hpos⟩
  exact he.not_gt (by simpa [total] using hi)

#print axioms total_difference
#print axioms total_mono
#print axioms vanishing_density

end ADM.Gowdy
