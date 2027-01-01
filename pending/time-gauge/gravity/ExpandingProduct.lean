import ExpandingGenerator
import OscillatorProfileLog

/-! # Joint polynomial clock and matter test functions -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open HalfFock
open HalfFock.Oscillator (generator)
open Weight (waveMul waveMul_apply)

def liftClock (a : P) (p : Wave) : Wave := waveMul (clockLabel.pull a) p

theorem liftClock_at (a : P) (p : Wave) (z : Q) :
    (liftClock a p).val z = a.val (sigma z) * p.val z := rfl

theorem liftClock_lit (b : ℂ) (p : Wave) : liftClock (lit b) p = b • p := rfl
theorem liftClock_add (a b : P) (p : Wave) :
    liftClock (a+b) p = liftClock a p + liftClock b p := by
  apply Subtype.ext
  funext z
  rw [w_add,liftClock_at,liftClock_at,liftClock_at,p_add,add_mul]

theorem liftClock_step (f : R) (a : P) (p : Wave) :
    liftClock (HalfFock.field f * a) p = reading f (liftClock a p) := by
  apply Subtype.ext
  funext z
  rw [reading,mult_apply,liftClock_at,liftClock_at,p_mul,field_val,coord_clock,mul_assoc]

theorem clock_derivative (c m : ℝ) (r : R) (a : P) (p : Wave) (z : Q) :
    (limitNormal c m r (liftClock a p)).val z =
      -Complex.I * rateH c * (d r a).val (sigma z) * p.val z +
      a.val (sigma z) * (limitNormal c m r p).val z := by
  induction a using polys_induction with
  | constant u =>
    rw [liftClock_lit,map_smul,w_smul,d_lit,p_zero,mul_zero,zero_mul,zero_add,lit_val]
  | add a b ih ik =>
    rw [liftClock_add,map_add,w_add,ih,ik,map_add,p_add,p_add]
    ring
  | step f a ih =>
    rw [liftClock_step,commute_apply,translates,LinearMap.smul_apply,Module.End.one_apply,
      w_add,w_smul,liftClock_at,reading,mult_apply,ih,d_step,p_add,p_smul,p_mul,p_mul,
      field_val,coord_clock,B_symm f r]
    rw [HalfFock.B]
    ring

theorem positive_clock (z : Q) : Half.Positive (sigma z) := fun x => by
  rw [sigma,read_halfDensity]
  exact Real.sqrt_pos.mpr (g_positive z x)

theorem relative_rate (r : R) (z : Q) :
    Oscillator.Profile.rate r (sigma z) = r * nu z := by
  apply eval_ext
  intro x
  rw [Oscillator.Profile.rate_eval r (positive_clock z),map_mul,
    div_eq_iff (positive_clock z x).ne',mul_assoc,← map_mul,nu_sigma,map_one,mul_one]

def jointTest (m : ℝ) (a p : P) : Wave := liftClock a ((matter m).pull p)

def actionAt (c m : ℝ) (r σ : R) (a p : P) : P :=
  (-Complex.I * rateH c * (d r a).val σ) • p +
    a.val σ • generator m (Oscillator.Profile.rate r σ) p

theorem joint_at (m : ℝ) (a p : P) (z : Q) : (jointTest m a p).val z =
    (a.val (sigma z) • p : P).val (coordinate m z) := rfl

theorem joint_equation {m : ℝ} (hm : 0 < m) (c : ℝ) (r : R) (a p : P) (z : Q) :
    (limitNormal c m r (jointTest m a p)).val z =
      (actionAt c m r (sigma z) a p).val (coordinate m z) := by
  rw [jointTest,clock_derivative,induces hm,matter_at,actionAt,p_add,p_smul,p_smul,relative_rate]

#print axioms liftClock_step
#print axioms clock_derivative
#print axioms positive_clock
#print axioms relative_rate
#print axioms joint_at
#print axioms joint_equation

end ADM.Quantum.Response
