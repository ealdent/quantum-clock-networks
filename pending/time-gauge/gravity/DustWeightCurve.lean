import DustCurve
import DustGeometry

/-!
# Profile derivatives and transport of the radial coefficients

The metric is held fixed along T + r f. The same profile derivative
gives the residual in the transport equation when f is the directional
derivative of T. These are identities at every finite order.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler DustSeries
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

theorem Ultralocal.real (r : ℝ) : Ultralocal (constR L r) := by
  intro q f v
  rw [Region.velocity_real, Region.velocity_real, mul_zero]

theorem Ultralocal.mul {a b : L} (ha : Ultralocal a) (hb : Ultralocal b) :
    Ultralocal (a * b) := by
  intro q f v
  rw [Region.velocity_mul, Region.velocity_mul, ha, hb]
  ring

theorem Ultralocal.smul {a : L} (ha : Ultralocal a) (r : ℝ) : Ultralocal (r • a) := by
  rw [Algebra.smul_def]
  exact (Ultralocal.real _).mul ha

theorem Transport.smul {X : Vec R} {a b : L} (h : Transport X a b) (r : ℝ) :
    Transport X (r • a) (r • b) := by
  simpa only [Algebra.smul_def, constR, zero_mul, zero_add] using (Transport.real r).mul h

namespace Dust

theorem weight_ultra (T : R) (n : ℕ) : Ultralocal (weight (B T) n) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [weight_0, constR, map_one] using Ultralocal.real 1
  | one => simpa only [weight_1, constR, map_zero] using Ultralocal.real 0
  | more n h _ =>
    rw [weight_succ_succ]
    exact ((B_ultra T).mul h).smul _

def dw (T f : R) : ℕ → L
  | 0 => 0
  | 1 => 0
  | n + 2 => -(((n : ℝ) + 1) • (dot T f * weight (B T) n))

@[simp] theorem dw_zero (T f : R) : dw T f 0 = 0 := rfl
@[simp] theorem dw_one (T f : R) : dw T f 1 = 0 := rfl

theorem dw_succ_succ (T f : R) (n : ℕ) :
    dw T f (n + 2) = -(((n : ℝ) + 1) • (dot T f * weight (B T) n)) := rfl

private theorem dw_shift {A : Type} [CommRing A] [Algebra ℝ A] (b d : A) (n : ℕ) :
    b * -(((n : ℝ) + 1) • (d * weight b n)) =
      ((n + 2 : ℕ) : ℝ) • (d * weight b (n + 2)) := by
  rw [mul_neg, mul_smul_comm, mul_left_comm b d, Nat.cast_add, Nat.cast_ofNat,
    ← mul_smul_comm ((n : ℝ) + 2) d, weight_step, mul_neg, mul_smul_comm]

private theorem dw_product {A : Type} [CommRing A] [Algebra ℝ A] (d a : A) (n : ℕ) :
    (-((n : ℝ) + 1) / ((n : ℝ) + 2)) •
      (((2:ℝ) • d) * a + (n : ℝ) • (d * a)) = -(((n : ℝ) + 1) • (d * a)) := by
  rw [smul_mul_assoc, ← add_smul, add_comm (2:ℝ), smul_smul,
    div_mul_cancel₀ _ (by positivity), neg_smul]

/-- Euler's identity with one varied direction. This step never
cancels B, which can vanish on an entire configuration. -/
theorem B_dw (T f : R) (n : ℕ) :
    B T * dw T f n = (n : ℝ) • (dot T f * weight (B T) n) := by
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 => exact dw_shift (B T) (dot T f) n

private theorem dw_step (T f : R) (n : ℕ) :
    (-((n : ℝ) + 1) / ((n : ℝ) + 2)) •
      (((2:ℝ) • dot T f) * weight (B T) n + B T * dw T f n) = dw T f (n+2) := by
  rw [B_dw]
  exact dw_product (dot T f) (weight (B T) n) n

theorem B_curve (T f : R) :
    Curve (fun r : ℝ => B (T + r • f)) ((2:ℝ) • dot T f) := by
  have hl : HasDerivAt (fun r : ℝ => 2 * r) 2 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul 2
  have hq : HasDerivAt (fun r : ℝ => r^2) 0 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).pow 2
  refine (((Curve.const (B T)).add (.term hl (dot T f))).add (.term hq (B f))).congr
    (fun r => (B_add T f r).symm) ?_
  rw [zero_add, zero_smul, add_zero]

theorem weight_curve (T f : R) (n : ℕ) :
    Curve (fun r : ℝ => weight (B (T + r • f)) n) (dw T f n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact Curve.const _
  | one => exact Curve.const _
  | more n h _ =>
    refine (((B_curve T f).mul h).smul (-((n : ℝ) + 1) / ((n : ℝ) + 2))).congr
      (fun _ => rfl) ?_
    rw [zero_smul, add_zero]
    exact dw_step T f n

theorem B_transport (T : R) (X : Vec R) :
    Transport X (B T) ((2:ℝ) • dot T (chart.dir X T)) := by
  intro z
  rw [B_spatial, map_smul, add_comm, two_mul, two_smul]

theorem weight_transport (T : R) (X : Vec R) (n : ℕ) :
    Transport X (weight (B T) n) (dw T (chart.dir X T) n) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [weight_0, dw_zero, constR, map_one] using Transport.real (X := X) 1
  | one => simpa only [weight_1, dw_one, constR, map_zero] using Transport.real (X := X) 0
  | more n h _ =>
    rw [weight_succ_succ, ← dw_step]
    exact ((B_transport T X).mul h).smul _

#print axioms weight_ultra
#print axioms B_dw
#print axioms B_curve
#print axioms weight_curve
#print axioms B_transport
#print axioms weight_transport
end Dust
end ADM.Quantum
