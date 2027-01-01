import GowdyGeometryMetric

/-!
# Coordinate derivatives of the diagonal metric

A, B and C below are half-logarithmic derivatives for the conformal
base block, the y direction and the z direction respectively.
-/

noncomputable section
namespace ADM.Gowdy
set_option maxHeartbeats 600000

def At (φ γ : Field) (p : ℝ × ℝ) := (dt γ p - dt φ p)/2
def Ax (φ γ : Field) (p : ℝ × ℝ) := (dx γ p - dx φ p)/2
def Bt (φ : Field) (p : ℝ × ℝ) := 1/p.1 - dt φ p/2
def Bx (φ : Field) (p : ℝ × ℝ) := -(dx φ p/2)
def Ct (φ : Field) (p : ℝ × ℝ) := dt φ p/2
def Cx (φ : Field) (p : ℝ × ℝ) := dx φ p/2

def ratioY (φ γ : Field) (p : ℝ × ℝ) := fiberY φ p / base φ γ p
def ratioZ (φ γ : Field) (p : ℝ × ℝ) := fiberZ φ p / base φ γ p

@[simp] theorem dt_zero (p : ℝ × ℝ) : dt 0 p = 0 := (hasDerivAt_const p.1 (0:ℝ)).deriv
@[simp] theorem dx_zero (p : ℝ × ℝ) : dx 0 p = 0 := (hasDerivAt_const p.2 (0:ℝ)).deriv
@[simp] theorem dt_neg (f : Field) (p : ℝ × ℝ) : dt (-f) p = -dt f p := by simp [dt]
@[simp] theorem dx_neg (f : Field) (p : ℝ × ℝ) : dx (-f) p = -dx f p := by simp [dx]

variable {φ γ : Field} (hφ : Regular φ) (p : ℝ × ℝ) (hp : 0 < p.1)
include hφ hp

theorem base_t (hγ : Regular γ) :
    HasDerivAt (fun s => base φ γ (s,p.2)) (2 * At φ γ p * base φ γ p) p.1 := by
  convert ((hγ.t p hp).sub (hφ.t p hp)).exp using 1
  simp only [base, At, Pi.sub_apply]
  ring

theorem base_x (hγ : Regular γ) :
    HasDerivAt (fun y => base φ γ (p.1,y)) (2 * Ax φ γ p * base φ γ p) p.2 := by
  convert ((hγ.x p hp).sub (hφ.x p hp)).exp using 1
  simp only [base, Ax, Pi.sub_apply]
  ring

theorem fiberY_t :
    HasDerivAt (fun s => fiberY φ (s,p.2)) (2 * Bt φ p * fiberY φ p) p.1 := by
  convert ((hasDerivAt_id' p.1).pow 2).mul (hφ.t p hp).neg.exp using 1
  simp only [fiberY, Bt, Pi.pow_apply, Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem fiberY_x :
    HasDerivAt (fun y => fiberY φ (p.1,y)) (2 * Bx φ p * fiberY φ p) p.2 := by
  convert (hφ.x p hp).neg.exp.const_mul (p.1^2) using 1
  simp only [fiberY, Bx, Pi.neg_apply]
  ring

theorem fiberZ_t :
    HasDerivAt (fun s => fiberZ φ (s,p.2)) (2 * Ct φ p * fiberZ φ p) p.1 := by
  convert (hφ.t p hp).exp using 1
  unfold fiberZ Ct
  ring

theorem fiberZ_x :
    HasDerivAt (fun y => fiberZ φ (p.1,y)) (2 * Cx φ p * fiberZ φ p) p.2 := by
  convert (hφ.x p hp).exp using 1
  unfold fiberZ Cx
  ring

#print axioms base_t
#print axioms base_x
#print axioms fiberY_t
#print axioms fiberY_x
#print axioms fiberZ_t
#print axioms fiberZ_x

end ADM.Gowdy
