import ModularTime.AmbientOperator

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Ambient
variable {p B s : ℝ} {x q u d : I → ℝ}

variable {y : ℝ}

theorem sine_low (l : 0 ≤ y) (h : y ≤ π/2) : y*(π-y) ≤ π*sin y := by
  let F := fun t => π*sin t-t*(π-t)
  have m : MonotoneOn F (Set.Icc 0 y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by unfold F;fun_prop)
      (by unfold F; fun_prop)
    intro t a
    obtain ⟨u,b⟩ := (interior_subset a : t ∈ Set.Icc 0 y)
    have w : HasDerivAt F (π*cos t - (1*(π-t)+t*(-1))) t :=
      ((hasDerivAt_sin t).const_mul π).sub ((hasDerivAt_id' t).mul
        ((hasDerivAt_id' t).const_sub π))
    rw [w.deriv]
    have g := one_sub_mul_le_cos u (b.trans h)
    have j := pi_pos
    field_simp at g
    linarith
  have v := m (Set.left_mem_Icc.mpr l) (Set.right_mem_Icc.mpr l) l
  simp [F] at v
  linarith

theorem sine (l : 0 ≤ y) (h : y ≤ π) : y*(π-y) ≤ π*sin y := by
  rcases le_total y (π/2) with a|a
  · exact sine_low l a
  have t := sine_low (sub_nonneg.mpr h) (by linarith : π-y ≤ π/2)
  rw [sin_pi_sub] at t
  linarith

theorem low (v : π < B) (l : 0 ≤ y) (h : y ≤ π) :
    π/2*(1-cos y)-B/(B-π)*sin y ≤ (B-π)*(y/(B-y)) := by
  have b := sub_pos.mpr v
  have e := sub_pos.mpr (h.trans_lt v)
  have r : y*(π-y)/(B-y) ≤ π*sin y/(B-π) :=
    (div_le_div_of_nonneg_right (sine l h) e.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg pi_pos.le (sin_nonneg_of_nonneg_of_le_pi l h))
        b (by linarith))
  have z : (B-π)*(y/(B-y)) = y-y*(π-y)/(B-y) := by field_simp;ring
  have g : B/(B-π)*sin y = sin y+π*sin y/(B-π) := by field_simp;ring
  rw [z,g]
  linarith [margolus l]

theorem high (v : π < B) (l : π ≤ y) (h : y < B) :
    π/2*(1-cos y)-B/(B-π)*sin y ≤ (B-π)*(y/(B-y)) := by
  have b := sub_pos.mpr v
  have e := sub_pos.mpr h
  have t := pi_pos.trans v
  have r := sin_le (sub_nonneg.mpr l)
  rw [sin_sub_pi] at r
  have z : (B-π)*(y/(B-y)) = π+B*((y-π)/(B-y)) := by field_simp;ring
  have u : (y-π)/(B-π) ≤ (y-π)/(B-y) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr l) e (by linarith)
  have k := mul_le_mul_of_nonneg_left r (div_nonneg t.le b.le)
  rw [mul_neg,div_mul_eq_mul_div B (B-π) (y-π),mul_div_assoc B (y-π)] at k
  rw [z]
  linarith [mul_le_mul_of_nonneg_left u t.le,
    mul_le_mul_of_nonneg_left (neg_one_le_cos y) pi_pos.le]

end Ambient

end Bandwidth

end ModularTime.Krylov
end
