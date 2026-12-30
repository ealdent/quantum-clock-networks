import GowdyDefectPair

/-! # Closed mixed primitive for two distinct frequencies -/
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

def cross (z : ℝ × ℝ) :=
  (k^2 * f.p z * g.q z + f.v z * g.u z - l^2 * g.p z * f.q z -
    g.v z * f.u z) / (k^2-l^2)

theorem cross_t (hk : k^2 ≠ l^2) (ht : 0 < t) (x : ℝ) :
    dt (f.cross g) (t,x) = f.p (t,x)*g.p (t,x)/t + t*f.u (t,x)*g.u (t,x) := by
  have h := ((((((f.pt ht x).const_mul (k^2)).mul (g.qt ht x)).add
    ((f.vt ht x).mul (g.ut ht x))).sub (((g.pt ht x).const_mul (l^2)).mul
      (f.qt ht x))).sub ((g.vt ht x).mul (f.ut ht x))).div_const (k^2-l^2)
  refine h.deriv.trans ?_
  dsimp only
  have hn := sub_ne_zero.mpr hk
  field_simp
  ring

theorem cross_x (hk : k^2 ≠ l^2) (t x : ℝ) :
    dx (f.cross g) (t,x) = f.p (t,x)*g.u (t,x) + g.p (t,x)*f.u (t,x) := by
  have h := ((((((f.px t x).const_mul (k^2)).mul (g.qx t x)).add
    ((f.vx t x).mul (g.ux t x))).sub (((g.px t x).const_mul (l^2)).mul
      (f.qx t x))).sub ((g.vx t x).mul (f.ux t x))).div_const (k^2-l^2)
  refine h.deriv.trans ?_
  dsimp only
  have hn := sub_ne_zero.mpr hk
  field_simp
  ring

theorem cross_smooth (z : ℝ × ℝ) (hz : 0 < z.1) : ContDiffAt ℝ ∞ (f.cross g) z := by
  obtain ⟨fq,fp,fu,fv⟩ := f.smooth z hz
  obtain ⟨gq,gp,gu,gv⟩ := g.smooth z hz
  unfold cross
  exact (((((fp.const_smul (k^2)).mul gq).add (fv.mul gu)).sub
    ((gp.const_smul (l^2)).mul fq)).sub (gv.mul fu)).div_const _

theorem cross_reg : Regular (f.cross g) :=
  regular_of_c2 fun z hz => (f.cross_smooth g z hz).of_le (WithTop.coe_le_coe.mpr le_top)

theorem smooth_q : Smooth2 f.q :=
  fun z hz => ((f.smooth z hz).1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt

theorem smooth_sum : Smooth2 (f.q + g.q) := f.smooth_q.add g.smooth_q

theorem cross_periodic {n m : ℕ} (u : Pair (n:ℝ)) (v : Pair (m:ℝ)) (t x : ℝ) :
    u.cross v (t,x+2*Real.pi) = u.cross v (t,x) := by
  obtain ⟨uq,up,uu,uv⟩ := u.periodic t x
  obtain ⟨vq,vp,vu,vv⟩ := v.periodic t x
  rw [cross,uq,up,uu,uv,vq,vp,vu,vv]
  rfl

#print axioms cross_t
#print axioms cross_x
#print axioms cross_reg

end Pair

end ADM.Gowdy.Defect
