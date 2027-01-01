import HalfLapseOperators
import WeightGenerators
import WeightProjectionBase
import HJHomogeneous

/-! # Dilation of the local lapse and its contractions

Freezing one coefficient at the configuration avoids assuming any
pointwise homogeneity from a statement about a single integral. -/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxHeartbeats 235000
set_option maxHeartbeats 1000000

def Pure (a : L) (d : ℝ) := ∀ f : R, Eigen (region.constant f * a) d

variable {a b : L} {d e : ℝ}

theorem pure_iff : Pure a d ↔ ∀ (z : Q) (f : R),
    avg (f * region.velocity z a (metricDilation.X z)) = d * avg (f * region.read z a) := by
  have formula (z : Q) (f : R) :
      (scaleAt (ofLabel (region.constant f * a))).val z =
        avg (f * region.velocity z a (metricDilation.X z)) := by
    rw [scaleAt_label,ofLabel_eval,metricDilation.value]
    change pairing (region.mom z _) (metricDilation.X z) = _
    rw [← region.euler,Region.velocity_mul,Region.velocity_const,Region.read_const,
      zero_mul,zero_add]
  have value (z : Q) (f : R) :
      (d • ofLabel (region.constant f * a)).val z = d * avg (f * region.read z a) := by
    change d * avg (region.read z (region.constant f * a)) = _
    rw [map_mul,Region.read_const]
  constructor
  · intro h z f
    rw [← formula,← value,h f]
  · intro h f
    apply Subtype.ext
    funext z
    rw [formula,value,h z f]

theorem Pure.mul (ha : Pure a d) (hb : Pure b e) : Pure (a*b) (d+e) := by
  apply pure_iff.mpr
  intro z f
  have l := pure_iff.mp ha z (f * region.read z b)
  have r := pure_iff.mp hb z (f * region.read z a)
  rw [Region.velocity_mul,map_mul (region.read z) a b,mul_add,map_add,add_mul]
  simp only [mul_comm,mul_left_comm] at l r ⊢
  exact congrArg₂ (·+·) l r

theorem Pure.toEigen (ha : Pure a d) : Eigen a d := by
  simpa only [map_one,one_mul] using ha 1

theorem pure_const (f : R) : Pure (region.constant f) 0 := by
  rw [pure_iff]
  intro z h
  rw [Region.velocity_const,mul_zero,map_zero,zero_mul]

theorem pure_volume : Pure metric.v (3/2) := volume_eigen

theorem pure_factor : Pure factor (-3/4) := by
  rw [pure_iff]
  intro z f
  let x := metricDilation.X z
  have h := pure_iff.mp pure_volume z (f * (region.read z factor)^3)
  have v := region.velocity_mul z (factor^2) metric.v x
  have t : factor^2 * metric.v = 1 := by rw [factor_sq,mul_comm,metric.volume]
  rw [t,show (1:L) = region.constant 1 by rw [map_one],Region.velocity_const,
    pow_two,Region.velocity_mul,map_mul] at v
  have r : region.read z factor ^ 2 * region.read z metric.v = 1 := by
    rw [← map_pow,← map_mul,t,map_one]
  have p : f * region.velocity z factor x =
      (-1/2:ℝ) • ((f * region.read z factor^3) * region.velocity z metric.v x) := by
    rw [Algebra.smul_def]
    apply eval_ext
    intro y
    have m := congrArg (eval y) r
    have n := congrArg (eval y) v
    simp only [map_add,map_mul,map_pow,map_one,map_zero,AlgHom.commutes] at m n ⊢
    rw [show algebraMap ℝ ℝ (-1/2) = -1/2 from rfl]
    linear_combination - eval y f * eval y (region.velocity z factor x) * m -
      (eval y f * eval y (region.read z factor) / 2) * n
  have q : f * region.read z factor^3 * region.read z metric.v = f * region.read z factor := by
    calc
      _ = f * region.read z factor * (region.read z factor^2 * region.read z metric.v) := by ring
      _ = _ := by rw [r,mul_one]
  rw [q] at h
  change avg (f * region.velocity z factor x) = _
  rw [p,map_smul,smul_eq_mul]
  change (-1/2:ℝ) * avg (f * region.read z factor^3 *
    region.velocity z metric.v (metricDilation.X z)) = _
  rw [h]
  ring

theorem pure_half : Pure halfDensity (3/4) := by
  have h := pure_factor.mul pure_volume
  rw [factor_volume,show (-3/4:ℝ) + 3/2 = 3/4 by norm_num] at h
  exact h

theorem pure_interaction (u : Interaction) : Pure u.val 0 := by
  rw [pure_iff]
  intro z f
  rw [u.field,dilation_scalar,mul_zero,mul_zero,map_zero,zero_mul]

theorem pure_curvature : Pure (energyDensity (Interaction.const 0) 0) (1/2) :=
  fun N => scale_curvature N

#print axioms pure_iff
#print axioms Pure.mul
#print axioms pure_factor
#print axioms pure_half
#print axioms pure_interaction
#print axioms pure_curvature
end ADM.Quantum.Half
