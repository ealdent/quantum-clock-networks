import ModularTime.ArcNodes

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Arc
variable (P : Arc) {x y z : ℝ}

theorem upper_trig :
    cos (P.φ-(P.T+P.d)) = -cos P.θ ∧ sin (P.φ-(P.T+P.d)) = sin P.θ := by
  rw [P.above,cos_sub,sin_sub,P.cosfull,P.sinfull,cos_neg,sin_neg,cos_add_pi,sin_add_pi]
  simp

theorem cancelling (b : P.balanced) : null P.points P.mass := by
  have k := P.common
  have v := P.Tpos
  obtain ⟨g,l⟩ := P.upper_trig
  apply null_of_rotated P.φ
  · rw [Fin.sum_univ_three]
    simp [mass,points,g,P.below,cos_sub_pi]
    field_simp
    ring
  rw [Fin.sum_univ_three]
  simp [mass,points,l,P.below,sin_sub_pi]
  unfold balanced at b
  field_simp
  linarith

/-- One and the same three-level solution for every width in the plateau. -/
theorem attains {α p W : ℝ} (a : 0 < α) (h : 0 < p) (l : p < 1)
    (b : P.balanced) (u : P.T+P.d ≤ W) (v : α/p < P.threshold) :
    Function.Injective P.points ∧ (∀ i, 0 ≤ P.points i ∧ P.points i ≤ W) ∧
    (∀ i, 0 < P.mass i) ∧ (∑ i, P.mass i = 1) ∧ null P.points P.mass ∧
    ∃ s, 0 < s ∧ Extra.setup (energy P.points s) P.mass α p 2 := by
  have j (i) := (P.support i).1
  have k (i) := (P.support i).2.2
  exact ⟨P.separate,fun i => ⟨j i,(P.support i).2.1.trans u⟩,k,P.normalized,P.cancelling b,
    P.realizes a h l v j k P.normalized (P.cancelling b) P.fits P.second⟩

end Arc

end Bandwidth

end ModularTime.Krylov
end
