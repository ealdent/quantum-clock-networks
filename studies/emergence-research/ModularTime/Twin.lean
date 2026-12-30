import ModularTime.Plateau

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Arc
variable (P : Arc) {x y z : ℝ}

def twin := P.φ = P.θ

theorem synchronized {a : ℝ} (l : π ≤ a) (g : sin a = 0) :
    ∃ Q : Arc, Q.a = a ∧ Q.twin := by
  have q : π/3 ≤ π/2 := by linarith [pi_pos]
  have j : Set.Icc 0 (π/3) ⊆ Crossing.square := Set.Icc_subset_Icc (le_refl _) q
  have m : ContinuousOn (fun z => Crossing.fit a z z) (Set.Icc 0 (π/3)) :=
    by unfold Crossing.fit;fun_prop
  have b : (0:ℝ) ≤ π/3 := by linarith [pi_pos]
  obtain ⟨u,⟨p,v⟩,e⟩ := intermediate_value_Ioo' b m
    (show (0:ℝ) ∈ Set.Ioo (Crossing.fit a (π/3) (π/3)) (Crossing.fit a 0 0)
      from ⟨Crossing.above l (j (Set.right_mem_Icc.mpr b)),
            Crossing.below l (j (Set.left_mem_Icc.mpr b))⟩)
  exact ⟨⟨a,u,u,l,g,p,v.le,p.le,v.trans_le q,sub_eq_zero.mp e⟩,rfl,rfl⟩

theorem pair (h : P.twin) : P.T-P.d = π := by
  rw [T,d,show P.φ = P.θ from h]
  ring

theorem center_price (h : P.twin) : P.threshold = (P.T^2+P.d^2)/(2*P.T^2) := by
  have b := P.Tpos
  have y := P.root
  rw [show P.φ = P.θ from h] at y
  rw [threshold,A,show P.φ = P.θ from h]
  field_simp
  linarith

theorem two_phase (h : P.twin) :
    sin (2*P.T) = sin (2*P.θ) ∧ cos (2*P.T) = cos (2*P.θ) := by
  have t : 2*P.T = 2*P.a+(2*P.θ+2*π) := by
    rw [T,show P.φ = P.θ from h]
    ring
  rw [t,sin_add,cos_add (2*P.a),P.sinfull,P.cosfull,sin_add_two_pi,cos_add_two_pi]
  simp

theorem separated_phase (h : P.twin) : 0 < sin (2*P.T) := by
  rw [(P.two_phase h).1]
  exact sin_pos_of_pos_of_lt_pi (by linarith [P.angle]) (by linarith [P.small,pi_pos])

theorem opposite_cos (h : P.twin) : cos (P.T+P.d) = -cos (2*P.T) := by
  rw [show P.T+P.d = 2*P.T-π by linarith [P.pair h],cos_sub_pi]

theorem opposite_sin (h : P.twin) : sin (P.T+P.d) = -sin (2*P.T) := by
  rw [show P.T+P.d = 2*P.T-π by linarith [P.pair h],sin_sub_pi]

end Arc

end Bandwidth

end ModularTime.Krylov
end
