import HalfTensor
import ADMVolumeSpatial
import EscapePotential

/-! # A metric where the normal commutator acts nontrivially on a one-normal wave -/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxHeartbeats 235000
set_option maxHeartbeats 1120000

theorem flat_v (t : ℝ) : (g (Escape.base t)).v = 1 := by
  apply eval_ext
  intro x
  change Real.sqrt (eval x (det (delta : Tensor R))) = eval x 1
  simp [det,delta]

theorem flat_half (t : ℝ) : region.read (Escape.base t) halfDensity = 1 := by
  apply eval_ext
  intro x
  rw [read_halfDensity,flat_v,map_one,Real.sqrt_one]

theorem subleading_zero (c : ℝ) (h : R) :
    region.calculus.value (Escape.base c) (subleading h) = 0 := by
  have hf : region.read (Escape.base c) factor = 1 := by
    have e := congrArg (region.read (Escape.base c)) factor_half
    rwa [map_mul,flat_half,mul_one,map_one] at e
  have k := Escape.U_base c h
  change avg (region.read (Escape.base c) (region.constant h *
    energyDensity (Interaction.const 0) 0)) = 0 at k
  change avg (region.read (Escape.base c) (subleading h)) = 0
  rwa [subleading,lapse,map_mul (region.read _),map_mul (region.read _),hf,mul_one,
    ← map_mul (region.read _)]

variable {u : Interaction} {Λ : ℝ} (s : Reference (effective u Λ))

theorem flat_response (h : R) :
    avg (h * coefficient u Λ (Escape.base s.t)) = s.amplitude * avg h := by
  have e := halfU_value u Λ h (Escape.base s.t)
  rw [split_halfU,HJ.value_add,subleading_zero,zero_add] at e
  rw [← e]
  change avg (region.read _ _) = _
  rw [generator,smearedHalf,map_mul (region.read _),map_mul (region.read _),
    Region.read_const,flat_half,s.value _ rfl,mul_one,mul_comm h]
  exact average_const integral _ _

theorem transport_average (X : Vec R) (h : R) :
    avg (HalfFock.transport X h) = (1/2 : ℝ) * avg (chart.dir X h) := by
  have e := total_derivative integral (h • X)
  rw [Electric.Chart.div_mul,map_add] at e
  change avg (h * chart.div X) + avg (chart.dir X h) = 0 at e
  rw [HalfFock.transport,map_add,map_smul,smul_eq_mul,mul_comm _ h]
  linarith

theorem defect_flat (f : R) :
    (defect u Λ 1 f f).val (Escape.base s.t) =
      (-(s.amplitude * ((1/2:ℝ) *
        avg (chart.dir ((g (Escape.base s.t)).metricShift 1 f) f))) : ℝ) := by
  have e := (g (Escape.base s.t)).volume
  rw [flat_v,one_mul] at e
  rw [defect_value,flat_response,transport_average,drag,e,one_smul,Complex.ofReal_neg]

include s in
theorem defect_ne {f : R} {x : Point} (h : gradientAt f x ≠ 0) :
    defect u Λ 1 f f ≠ 0 := by
  have e := deform_strict f (Escape.base s.t) h
  rw [deform_volume,volume_value,neg_lt_zero,flat_v,mul_one] at e
  intro k
  have q := defect_flat s f
  rw [k,Submodule.coe_zero,Pi.zero_apply,eq_comm,Complex.ofReal_eq_zero] at q
  exact (neg_ne_zero.mpr (mul_ne_zero s.nonzero
    (mul_ne_zero (by norm_num) e.ne'))) q

theorem restricted_noncommuting {f : R} {x : Point} (h : gradientAt f x ≠ 0) :
    normalOp s 1 (normalOp s f (normalOp s f (start _))) ≠
      normalOp s f (normalOp s 1 (normalOp s f (start _))) := by
  intro e
  exact defect_ne s h (congrArg Subtype.val (sub_eq_zero.mpr e))

#print axioms flat_response
#print axioms transport_average
#print axioms defect_flat
#print axioms defect_ne
#print axioms restricted_noncommuting
end ADM.Quantum.Half
