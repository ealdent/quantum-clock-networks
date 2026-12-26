import ClockFlow.GroundBlocks

/-! Sharp blank probability for every possible ground weight. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexOrder
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [Nonempty I]
  {X Y : Matrix J I ℂ}

def attains (X Y : Matrix J I ℂ) (b d g : ℝ) :=
  ∃ W, density W ∧ avg W (side X) = b ∧ avg W (side Y) = d ∧ avg W (plane X Y) = g

theorem unit_weights (h : Images X Y) {b d g : ℝ} (r : region b d g) (m : b+d = 1) :
    attains X Y b d g := by
  let t := g-1/2
  have z : t^2 ≤ b*d := by
    unfold t
    have v := r.2.2.2
    rw [sub_sub, m] at v
    nlinarith
  have p : density (uniform I (joint X Y b d t)) := by
    refine ⟨(joint_positive X Y r.1 r.2.1 z).smul
      (by positivity : 0 ≤ (Fintype.card I : ℝ)⁻¹),?_⟩
    rw [joint_weight h,m,Complex.ofReal_one]
  have a := read_pair h b d t
  have k : avg (uniform I (joint X Y b d t)) (side Y) = d := by
    rw [turn]
    exact (read_pair (opposite h) d b t).1
  refine ⟨_,p,a.1,k,?_⟩
  have u := ground_mass p.1 X Y
  rw [a.1,k,a.2,m] at u
  unfold t at u
  linarith

theorem optimum (h : Images X Y) {g : ℝ} (p : 0 ≤ g) (q : g ≤ 1) :
    attains X Y (1/2+Real.sqrt (g*(1-g))) (1/2-Real.sqrt (g*(1-g))) g := by
  have k := Real.sq_sqrt (mul_nonneg p (sub_nonneg.mpr q))
  apply unit_weights h
  · refine ⟨by positivity,?_,by linarith,?_⟩
    · nlinarith [sq_nonneg (g-1/2)]
    nlinarith
  ring

end ClockFlow.GroundRelation
