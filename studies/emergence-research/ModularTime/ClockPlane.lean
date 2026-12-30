import ModularTime.LagEquality

noncomputable section
namespace ModularTime.SpectrumTest
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure ℝ} [IsFiniteMeasure μ]

namespace Device
variable (A : Device H)

def axis (t : ℝ) := (2:ℂ) • A.U t A.v - A.g

theorem translate (s t : ℝ) : A.U s (A.axis t) = A.axis (s+t) := by
  rw [axis,map_sub,map_smul,A.law,A.steady,axis]

theorem steady_inner (t : ℝ) : ⟪A.g,A.U t A.v⟫_ℂ = (A.p : ℂ) := by
  have e := (A.U t).inner_map_map A.g A.v
  rw [A.steady] at e
  rw [e,← show A.P A.v = A.v from A.same,← A.sym]
  change ⟪A.v,A.v⟫_ℂ = (A.p : ℂ)
  rw [inner_self_eq_norm_sq_to_K,p,Complex.ofReal_pow]
  rfl

variable {A}

theorem Ideal.orthogonal (k : A.Ideal) (t : ℝ) : ⟪A.g,A.axis t⟫_ℂ = 0 := by
  rw [axis,inner_sub_right,inner_smul_right,A.steady_inner,inner_self_eq_norm_sq_to_K,
    A.unit,k.half]
  norm_num

theorem Ideal.orthogonal' (k : A.Ideal) (t : ℝ) : ⟪A.axis t,A.g⟫_ℂ = 0 := by
  rw [← inner_conj_symm,k.orthogonal,map_zero]

theorem Ideal.legs (k : A.Ideal) (s t : ℝ) :
    ⟪A.U s A.v,A.U t A.v⟫_ℂ = (signal (t-s) : ℂ) := by
  have e := (A.U s).inner_map_map A.v (A.U (t-s) A.v)
  rw [A.law,show s+(t-s) = t by ring] at e
  rw [e,k.gram]

theorem Ideal.circle (k : A.Ideal) (s t : ℝ) :
    ⟪A.axis s,A.axis t⟫_ℂ = (cos (π*(t-s)) : ℂ) := by
  rw [axis,inner_sub_left,inner_smul_left,k.orthogonal,sub_zero,axis,
    inner_sub_right,inner_smul_right,k.legs,← inner_conj_symm (A.U s A.v) A.g,
    A.steady_inner,k.half,signal]
  norm_num [map_ofNat]
  ring

end Device

end ModularTime.SpectrumTest

