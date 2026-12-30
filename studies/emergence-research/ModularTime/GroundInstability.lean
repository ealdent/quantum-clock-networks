import ModularTime.AntiPhase

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {J : H → H → K}
namespace Frame
variable [CompleteSpace H] (C : Frame H) {z : ℂ} {ξ : K} {x : H}

omit [CompleteSpace H] in
/-- For arbitrarily small excited probability s, an explicit pure state
misses every passing ray by at least s in infidelity. Yet its rejection
probability is no greater than 4 s². -/
theorem reversal_witness (h : copies J) {s : ℝ} (p : 0 < s) (b : s ≤ 1/2) :
    ∃ x : H, ‖x‖ = 1 ∧ prob C.g x = 1-s ∧
      (∀ y ∈ C.passed, s ≤ missed x y) ∧
      ∃ ξ ∈ accepted J C.passed, ‖J x x-ξ‖^2 = 4*s^2 := by
  let a := 1-s
  have v : 0 < a := by unfold a;linarith
  have u : a < 1 := by unfold a;linarith
  let z := node a 0
  let r : ℂ := ↑(Real.sqrt a)
  let V := C.tailVec z
  have D : ‖r‖^2 = a := by
    rw [show r = ↑(Real.sqrt a) from rfl,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt v.le]
  have t : 1+‖V‖^2 = 1/a := C.mass_tail v u _
  have l : ‖V‖^2 ≤ 1 := by
    have q : 1/a ≤ 2 := (div_le_iff₀ v).mpr (by unfold a;linarith)
    linarith
  have o : ‖r‖^2*‖V‖^2 = s := by
    rw [D]
    have y := (eq_div_iff v.ne').mp t
    linarith [show a = 1-s from rfl]
  obtain ⟨ξ,m,k⟩ := h.witness (g := C.g) (v := V) (S := C.passed) r (Or.inl rfl)
    (C.raw_mem v u 0)
  refine ⟨r • (C.g-V),?_,?_,?_,ξ,m,by rw [k,o]⟩
  · have y : ‖r • (C.g-V)‖^2 = 1 := by
      rw [norm_smul,mul_pow,D,C.minus_tail,t,mul_one_div,div_self v.ne']
    nlinarith [norm_nonneg (r • (C.g-V))]
  · rw [prob,inner_smul_right,inner_sub_right,C.ground,C.tail_ortho,sub_zero,mul_one,D]
  · intro y g
    have e := C.closest (setting v u 0).1 l r y g
    rw [D] at e
    rw [show 1-a = s by unfold a; ring] at e
    exact e

end Frame

end ModularTime.Comparison.Noise
end
