import ConformalExtract

/-! # Mixed polarization with the metric trace in fixed torus coordinates -/
noncomputable section
namespace ADM.Quantum.Conformal
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000


def ratio : L := diag metric.q * metric.w
def cross : L := region.space.dir (flux metric.v) ratio

def mix (a : L) : L :=
  Z metric.v (Z ratio a) - Z (diag metric.q) (Z 1 a) + Z (diag metric.q) a

theorem v_ratio : metric.v * ratio = diag metric.q := by
  rw [ratio,mul_left_comm,metric.volume,mul_one]

theorem Z_diag (f : L) : Z f (diag metric.q) = 2 * f * diag metric.q := by
  simp only [diag,map_sum,Z_q,Finset.mul_sum]

private theorem cancel {A : Type} [CommRing A] (f r v x : A)
    (e : 3*f*v*r + v*x = 2*f*(v*r)) :
    v*x = v * -(f*r) := by
  linear_combination e

theorem Z_ratio (f : L) : Z f ratio = -(f * ratio) := by
  have e := congrArg (Z f) v_ratio
  rw [Z_mul,Z_v,Z_diag,← v_ratio] at e
  have h : metric.v * Z f ratio = metric.v * -(f * ratio) :=
    cancel f ratio metric.v _ e
  have w := congrArg (metric.w * ·) h
  simpa only [← mul_assoc,mul_comm metric.w metric.v,metric.volume,one_mul] using w

private theorem neg_smul {A : Type} [CommRing A] [Algebra ℝ A] (x : A) :
    (-1:ℝ) • x = -x := by
  rw [Algebra.smul_def,map_neg,map_one,neg_one_mul]

theorem Z_neg (f a : L) : Z (-f) a = -Z f a := by
  have n (x : L) : (-1:ℝ) • x = -x := neg_smul x
  rw [← n f,Z_smul,n]

theorem mix_eq (a : L) : mix a = polar metric.v ratio a := by
  rw [mix,polar,Z_ratio,v_ratio,Z_neg]
  ring

theorem mix_curvature : mix curvature = 4 * cross := by
  rw [mix_eq,polar_curvature,cross]

#print axioms v_ratio
#print axioms Z_diag
#print axioms Z_ratio
#print axioms mix_eq
#print axioms mix_curvature
end ADM.Quantum.Conformal
