import ExpandingBorn

/-! # The fixed detector at an actual geometric reading -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open HalfFock (embed P Space field)
open HalfFock.Oscillator.Profile (Positive excited excited_ne excited_orthogonal excited_initial state state_core state_chain)
open HalfFock.Oscillator.Profile.Readout (projector probability probability_formula)
open scoped InnerProductSpace ComplexConjugate
namespace Moving

variable {m c : ℝ} {U : Q → R} {z : Q}

open ShapeTime (Regular reference run)

def visit (c s : ℝ) (z : Q) : Q :=
  run (rateH c) z (s • (1:R) - ShapeTime.clock (rateH c) z)

theorem visit_regular (c s : ℝ) (h : Regular z) : Regular (visit c s z) :=
  ShapeTime.run_regular _ h _

theorem visit_reference (c s : ℝ) (z : Q) : reference (visit c s z) = reference z :=
  ShapeTime.run_reference _ _ _

theorem visit_time (s : ℝ) (hc : c ≠ 0) (h : Regular z) :
    ShapeTime.clock (rateH c) (visit c s z) = s • (1:R) := by
  rw [visit,ShapeTime.run_clock (rate_nonzero hc) h,add_sub_cancel]

theorem visit_volume (s : ℝ) (hc : c ≠ 0) (h : Regular z) :
    sigma (visit c s z) = target c s (reference z) := by
  apply eval_ext
  intro x
  have b := congrArg (eval x) (visit_time s hc h)
  rw [←elapsed _ (visit_regular c s h),visit_reference,
    HalfFock.Oscillator.Profile.elapsed_eval _ (ShapeTime.reference_pos h) (positive_clock _),
    map_smul,map_one,smul_eq_mul,mul_one] at b
  have p := ShapeTime.reference_pos h x
  have a := (div_eq_iff (rate_nonzero hc)).mp b
  rw [target,map_smul,smul_eq_mul,mul_comm (rateH c),←a,
    Real.exp_log (div_pos (positive_clock _ x) p),div_mul_cancel₀ _ p.ne']

theorem visit_detector (m s : ℝ) (hc : c ≠ 0) (h : Regular z) :
    embed (hand m c reference s (visit c s z)) = detector (reference z) := by
  rw [at_target m s hc (ShapeTime.reference_pos (visit_regular c s h)),
    visit_reference,visit_volume s hc h,HalfFock.Oscillator.Profile.state_self]

theorem intrinsic_probability (m s t : ℝ) (hc : c ≠ 0) (h : Regular z) :
    probability (detector (reference z)) (embed (hand m c reference t (visit c s z))) =
      (1 + Real.cos (m*(t-s))) / 2 := by
  rw [←visit_detector m s hc h]
  exact law m c (ShapeTime.reference_pos (visit_regular c s h)) s t

theorem intrinsic_test (m s t : ℝ) (hc : c ≠ 0) (h : Regular z) :
    Solves m c z (select (hand m c reference s) (hand m c reference t)) :=
  (intrinsic c h).test hc m s ((intrinsic c h).hand hc m t)

#print axioms visit_time
#print axioms visit_volume
#print axioms visit_detector
#print axioms intrinsic_probability
#print axioms intrinsic_test
end Moving

end ADM.Quantum.Response
