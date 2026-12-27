import Frontiers.path_capacity.extensions.DateWeights

/-! With two dates and balanced total mass, any remaining uncertainty in the bit strictly attenuates a nonzero endpoint bias. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead

namespace Orbit
variable {C : Clock d} (R : Orbit C) (μ ν : Measure Interval)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem samples (h : extreme μ) :
    R.avg μ = early μ • R.state start + (1-early μ) • R.state finish := by
  ext i j
  rw [avg,Source.average,Matrix.of_apply,sum_ends μ h,late μ h]
  rfl

theorem total (e : phase μ π + phase ν π = 0) :
    R.avg μ + R.avg ν = R.state start + R.state finish := by
  obtain ⟨h,k⟩ := either_end μ ν e
  rw [R.samples μ h,R.samples ν k,show early ν = 1 - early μ by linarith [opposite μ ν e]]
  module

theorem signed (e : phase μ π + phase ν π = 0) :
    R.avg μ - R.avg ν = (2*early μ-1) • (R.state start - R.state finish) := by
  obtain ⟨h,k⟩ := either_end μ ν e
  rw [R.samples μ h,R.samples ν k,show early ν = 1 - early μ by linarith [opposite μ ν e]]
  module

theorem shrinks (e : phase μ π + phase ν π = 0)
    {F G : CMat (Fin d)} (t : F+G=1) :
    score (R.avg μ) (R.avg ν) F G - 1/2 =
      (2*early μ-1) * (score (R.state start) (R.state finish) F G - 1/2) := by
  have a (x) : (R.state x).trace = 1 := R.path.tr x
  rw [bias (R.normalized μ) (R.normalized ν) t,bias (a _) (a _) t,
    R.signed μ ν e,add_sub_cancel_left,add_sub_cancel_left]
  rw [value,value,mul_smul_comm,trace_smul,Complex.smul_re,smul_eq_mul]
  ring

end Orbit

end
end DateBit
