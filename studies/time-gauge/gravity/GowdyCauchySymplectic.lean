import GowdyCauchyFlow
import GowdyBackPolar

/-!
# Conservation of the canonical pairing without a spectral cutoff

The conserved pairing of any two periodic solutions is the integrated
Wronskian with momentum t φ_t. Its spatial current is periodic. Neither
of the solutions is required to satisfy the residual momentum constraint.
-/
noncomputable section
namespace ADM.Gowdy.Cauchy
open Set Real Back
set_option maxHeartbeats 780000

variable {s t : ℝ}

def density (f g : Wave) (q : ℝ × ℝ) :=
  q.1 * (f.field q * dt g.field q - dt f.field q * g.field q)

def current (f g : Wave) (q : ℝ × ℝ) :=
  q.1 * (f.field q * dx g.field q - dx f.field q * g.field q)

theorem density_smooth (f g : Wave) : Smooth1 (density f g) := by
  intro p hp
  exact contDiffAt_fst.mul ((((f.smooth.at_point p hp).of_le (by norm_num)).mul
    (g.smooth.first_t p hp)).sub ((f.smooth.first_t p hp).mul
      ((g.smooth.at_point p hp).of_le (by norm_num))))

theorem current_smooth (f g : Wave) : Smooth1 (current f g) := by
  intro p hp
  exact contDiffAt_fst.mul ((((f.smooth.at_point p hp).of_le (by norm_num)).mul
    (g.smooth.first_x p hp)).sub ((f.smooth.first_x p hp).mul
      ((g.smooth.at_point p hp).of_le (by norm_num))))

theorem current_period (f g : Wave) : Periodic (current f g) := by
  intro u hu x
  simp only [current,f.periodic u hu x,g.periodic u hu x,
    f.periodic.space f.smooth.regular u hu x,g.periodic.space g.smooth.regular u hu x]

theorem current_balance (f g : Wave) (ht : 0 < t) (x : ℝ) :
    dt (density f g) (t,x) = dx (current f g) (t,x) := by
  have ft := f.smooth.regular.t (t,x) ht
  have gt := g.smooth.regular.t (t,x) ht
  have fx := f.smooth.regular.x (t,x) ht
  have gx := g.smooth.regular.x (t,x) ht
  have a := (hasDerivAt_id' t).mul ((ft.mul (g.smooth.regular.tt (t,x) ht)).sub
    ((f.smooth.regular.tt (t,x) ht).mul gt))
  have b := ((fx.mul (g.smooth.regular.xx (t,x) ht)).sub
    ((f.smooth.regular.xx (t,x) ht).mul gx)).const_mul t
  have fe := f.solves (t,x) ht
  have ge := g.solves (t,x) ht
  simp only [wave] at fe ge
  refine a.deriv.trans (Eq.trans ?_ b.deriv.symm)
  simp only [Pi.sub_apply,Pi.mul_apply]
  field_simp at fe ge
  linear_combination f.field (t,x) * ge - g.field (t,x) * fe

def pairing (f g : Wave) (t : ℝ) := ∫ x in 0..2*π, density f g (t,x)

theorem pairing_conserved (f g : Wave) (hs : 0 < s) (ht : 0 < t) :
    pairing f g t = pairing f g s := by
  have hd := (density_smooth f g).cont
  have hc := (current_smooth f g).dx_cont
  apply sub_eq_zero.mp
  unfold pairing
  rw [← intervalIntegral.integral_sub ((space_cont hd ht).intervalIntegrable _ _)
    ((space_cont hd hs).intervalIntegrable _ _)]
  calc
    _ = ∫ x in 0..2*π, ∫ u in s..t, dx (current f g) (u,x) := by
      apply intervalIntegral.integral_congr
      intro x _
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => density f g (u,x))
        (fun u hu => ?_) (time_integrable hc hs ht x)
      have hp := time_pos hs ht hu
      rw [← current_balance f g hp]
      exact (density_smooth f g).t (u,x) hp
    _ = ∫ u in s..t, ∫ x in 0..2*π, dx (current f g) (u,x) := halfPlane_swap hc hs ht _ _
    _ = ∫ _ in s..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hp := time_pos hs ht hu
      dsimp only
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => current f g (u,x))
        (fun x _ => (current_smooth f g).x (u,x) hp) ((space_cont hc hp).intervalIntegrable _ _)]
      exact sub_eq_zero.mpr (by simpa using current_period f g u hp 0)
    _ = 0 := by simp

namespace Data

def omega (d e : Data) := ∫ x in 0..2*π, d.g x * e.p x - d.p x * e.g x

def toWave {d : Data} (h : d.Circle) (hs : 0 < s) : Wave :=
  ⟨d.solution s, d.solution_c2 hs, d.solution_wave hs, d.solution_period h hs⟩

theorem pairing_trace {d e : Data} (f g : Wave) (hf : Trace d t f.field) (hg : Trace e t g.field) :
    pairing f g t = omega d e := by
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [density]
  rw [← (hf x).1,← (hf x).2,← (hg x).1,← (hg x).2]
  ring

theorem flow_omega {d e : Data} (h : d.Circle) (k : e.Circle) (hs : 0 < s) (ht : 0 < t) :
    omega (d.flow hs ht) (e.flow hs ht) = omega d e := by
  rw [← pairing_trace (toWave h hs) (toWave k hs) (d.flow_trace hs ht) (e.flow_trace hs ht),
    pairing_conserved _ _ hs ht]
  exact pairing_trace _ _ (d.solution_initial hs) (e.solution_initial hs)

end Data
#print axioms density_smooth
#print axioms current_smooth
#print axioms current_period
#print axioms current_balance
#print axioms pairing_conserved
#print axioms Data.pairing_trace
#print axioms Data.flow_omega
end ADM.Gowdy.Cauchy
