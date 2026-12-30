import ModularTime.StepSlope

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

theorem cosine_add (s t : ℝ) :
    cosine (s+t) = cosine s*cosine t - (19/9)*arc s*arc t := by
  have b := speed_pos.ne'
  rw [← speed_sq,cosine,mul_add,Real.cos_add,cosine,cosine,arc,arc]
  field_simp

theorem arc_add (s t : ℝ) : arc (s+t) = arc s*cosine t + cosine s*arc t := by
  rw [arc,mul_add,Real.sin_add,arc,arc,cosine,cosine]
  ring

theorem phase_group (s t : ℝ) : common (s+t) = common s*common t := by
  rw [common,Complex.ofReal_add,mul_add,Complex.exp_add,common,common]

theorem one (s t : ℝ) : inPlace (s+t) = inPlace s*inPlace t + away s*away t / 3 := by
  unfold inPlace away
  rw [phase_group,cosine_add,arc_add]
  push_cast
  ring_nf
  norm_num

theorem two (s t : ℝ) :
    away (s+t) = inPlace s*away t + away s*inPlace t - 8*away s*away t/3 := by
  unfold inPlace away
  rw [phase_group,arc_add]
  push_cast
  ring

def response (t : ℝ) : Pair :=
  !![inPlace t,away t/3; away t,inPlace t-8*away t/3]

theorem composes (s t : ℝ) : response (s+t) = response s * response t := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [response,Matrix.mul_apply,Fin.sum_univ_two,one,two] <;> ring

theorem origin : response 0 = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [response,initial.1,initial.2]

end ModularTime.RayModel
end
