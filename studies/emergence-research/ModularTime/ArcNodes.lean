import ModularTime.ArcDual

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Arc
variable (P : Arc) {x y z : ℝ}

def balanced := P.T*sin P.φ*cos P.θ = P.d*cos P.φ*sin P.θ
def points : Fin 3 → ℝ := ![0,P.T-P.d,P.T+P.d]
def mass : Fin 3 → ℝ := ![cos P.θ/(cos P.θ+cos P.φ),
   cos P.φ/(cos P.θ+cos P.φ)*((P.T+P.d)/(2*P.T)),
   cos P.φ/(cos P.θ+cos P.φ)*((P.T-P.d)/(2*P.T))]

theorem common : 0 < cos P.θ+cos P.φ := by linarith [P.cosge,P.cpositive]

theorem support (i : Fin 3) : 0 ≤ P.points i ∧ P.points i ≤ P.T+P.d ∧ 0 < P.mass i := by
  have j := P.common
  have h := P.cpositive
  have v := P.dpos
  have a := P.Tpos
  have d := sub_pos.mpr P.gap
  have c : 0 < cos P.θ := by linarith [P.cosge]
  fin_cases i <;> simp only [points,mass] <;> norm_num <;>
    repeat' first | constructor | positivity | linarith

theorem separate : Function.Injective P.points := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [points] at * <;> linarith [P.dpos,P.gap]

theorem fits (i : Fin 3) : P.slack (P.points i) = 0 := by
  obtain ⟨a,l,_⟩ := P.support i
  rw [P.equality a (by linarith [P.gap])]
  fin_cases i <;> simp [points]

theorem normalized : ∑ i, P.mass i = 1 := by
  have h := P.common
  have t := P.Tpos
  rw [Fin.sum_univ_three]
  simp [mass]
  field_simp
  ring

theorem second : ∑ i, P.mass i*P.points i^2 = P.T*mean P.points P.mass := by
  have h := P.common
  have t := P.Tpos
  rw [mean,Fin.sum_univ_three,Fin.sum_univ_three]
  simp [points,mass]
  field_simp
  ring

theorem below : P.φ-(P.T-P.d) = P.θ-π := by unfold T d;ring
theorem above : P.φ-(P.T+P.d) = -(P.θ+π)-2*P.a := by unfold T d;ring

theorem sinfull : sin (2*P.a) = 0 := by rw [sin_two_mul,P.along];ring
theorem cosfull : cos (2*P.a) = 1 := by
  rw [cos_two_mul]
  nlinarith [sin_sq_add_cos_sq P.a,P.along]

end Arc

end Bandwidth

end ModularTime.Krylov
end
