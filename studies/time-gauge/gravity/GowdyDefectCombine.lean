import GowdyDefectCross

/-! # Exact two-pair superposition, including the nonlinear metric coefficient -/
noncomputable section
namespace ADM.Gowdy.Defect
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 215000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 1250000
set_option maxRecDepth 2300

namespace Pair

variable {l k t : ℝ} (f : Pair l) (g : Pair k)

def level (t : ℝ) :=
  (f.c.p t^2 + f.s.p t^2 + l^2*t^2*(f.c.q t^2 + f.s.q t^2))/4

def slope := -l * f.c.angular f.s / 2

theorem gamma_eq (t x : ℝ) : f.G (t,x) = f.level t + f.p (t,x)*f.q (t,x)/2 + f.slope*x := by
  simp only [G,Mode.pairGamma,Mode.drift,level,p,q,slope]
  ring

theorem smooth_G : Smooth2 f.G := by
  intro z hz
  have ht : Ioi 0 ∈ 𝓝 z.1 := isOpen_Ioi.mem_nhds hz
  have hq := f.c.smooth.1.contDiffAt ht
  have hp := f.c.smooth.2.contDiffAt ht
  have hr := f.s.smooth.1.contDiffAt ht
  have hs := f.s.smooth.2.contDiffAt ht
  obtain ⟨hq',hp',_⟩ := f.smooth z hz
  have he : f.G = (fun y => f.level y.1 + f.p y*f.q y/2 + f.slope*y.2) :=
    funext (fun y => f.gamma_eq y.1 y.2)
  rw [he]
  suffices ContDiffAt ℝ ∞ (fun y => f.level y.1 + f.p y*f.q y/2 + f.slope*y.2) z from
    (this.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  unfold level
  fun_prop

def joined := f.G + g.G + f.cross g

theorem smooth_joined : Smooth2 (f.joined g) :=
  (f.smooth_G.add g.smooth_G).add fun z hz =>
    ((f.cross_smooth g z hz).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt

theorem dt_sum (z : ℝ × ℝ) (hz : 0 < z.1) :
    dt (f.q+g.q) z = (dt f.q + dt g.q) z :=
  ((f.regular.t z hz).add (g.regular.t z hz)).deriv

theorem dx_sum (z : ℝ × ℝ) (hz : 0 < z.1) :
    dx (f.q+g.q) z = (dx f.q + dx g.q) z :=
  ((f.regular.x z hz).add (g.regular.x z hz)).deriv

theorem wave_sum (z : ℝ × ℝ) (hz : 0 < z.1) : wave (f.q+g.q) z = 0 := by
  have ht : dt (dt f.q + dt g.q) z = dt (dt f.q) z + dt (dt g.q) z :=
    ((f.regular.tt z hz).add (g.regular.tt z hz)).deriv
  have hx : dx (dx f.q + dx g.q) z = dx (dx f.q) z + dx (dx g.q) z :=
    ((f.regular.xx z hz).add (g.regular.xx z hz)).deriv
  rw [wave,dt_congr (f.dt_sum g) z hz,dx_congr (f.dx_sum g) z hz,
    f.dt_sum g z hz,Pi.add_apply,ht,hx]
  have h := (f.solves z hz).1
  have e := (g.solves z hz).1
  unfold wave at h e
  linear_combination h+e

theorem together (hk : k^2 ≠ l^2) : Reduced (f.q+g.q) (f.joined g) := by
  rintro ⟨t,x⟩ ht
  change 0 < t at ht
  have hf := f.solves (t,x) ht
  have hg := g.solves (t,x) ht
  refine ⟨f.wave_sum g _ ht,?_,?_⟩
  · refine ((((f.greg.t (t,x) ht).add (g.greg.t (t,x) ht)).add
      ((f.cross_reg g).t (t,x) ht)).deriv).trans ?_
    rw [hf.2.1,hg.2.1,cross_t _ _ hk ht,energy,energy,energy,dt_sum _ _ _ ht,dx_sum _ _ _ ht]
    simp only [Pi.add_apply,f.dt_q ht,g.dt_q ht,f.dx_q,g.dx_q]
    field_simp
    ring
  · refine ((((f.greg.x (t,x) ht).add (g.greg.x (t,x) ht)).add
      ((f.cross_reg g).x (t,x) ht)).deriv).trans ?_
    rw [hf.2.2,hg.2.2,cross_x _ _ hk,flux,flux,flux,dt_sum _ _ _ ht,dx_sum _ _ _ ht]
    simp only [Pi.add_apply,f.dt_q ht,g.dt_q ht,f.dx_q,g.dx_q]
    field_simp
    ring

theorem vacuum_sum (hk : k^2 ≠ l^2) : Vacuum (f.q+g.q) (f.joined g) :=
  (vacuum_iff_C2 (f.smooth_sum g) (f.smooth_joined g)).mpr (f.together g hk)

#print axioms gamma_eq
#print axioms together
#print axioms vacuum_sum

end Pair

end ADM.Gowdy.Defect
