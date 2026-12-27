import Frontiers.path_capacity.extensions.ArcLength

/-! Sharp continuous optimization with a lower bound on the individual
or mean state entropy. Two equiprobable endpoints always suffice. -/
namespace PathMoments
open Real Matrix SignalInfo SignalRead MeasureTheory Finset PathCode PathQubit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace
noncomputable section

variable {L w : ℝ}

theorem tilt_exists {r : ℝ} (a : 0 ≤ w) (b : w ≤ r) (c : r ≤ 1) :
    ∃ A : Tilt, A.θ = arccos r ∧ A.h * cos A.θ = w ∧ (w = 0 → A.h = 0) := by
  have n := a.trans b
  have h : 0 ≤ w/r := div_nonneg a n
  have m : w/r ≤ 1 := div_le_one_of_le₀ b n
  let A : Tilt := ⟨arccos r,arccos_nonneg _,arccos_le_pi_div_two.mpr n,
    Real.sqrt (1-(w/r)^2),w/r,h,by rw [Real.sq_sqrt (by nlinarith)]; ring⟩
  refine ⟨A,rfl,?_,fun e => show w/r = 0 by rw [e,zero_div]⟩
  change w/r*cos (arccos r) = w
  rw [cos_arccos (by linarith) c]
  rcases n.eq_or_lt with e|e
  · rw [← e,mul_zero]
    linarith
  exact div_mul_cancel₀ _ e.ne'

theorem tilt_optimum (a : 0 ≤ L) (b : w ∈ Set.Icc (0:ℝ) 1) :
    ∃ A : Tilt, A.path.budget L ∧ A.θ = min (usable L) (arccos w) ∧
      A.h * cos A.θ = w ∧ (w = 0 → A.h = 0) ∧
      A.path.information balanced = noisyInfo w L := by
  obtain ⟨u,v⟩ := capped a
  have k := cos_floor u v
  obtain ⟨A,e,f,p⟩ := tilt_exists b.1 (le_max_left w (cos (usable L)))
    (max_le b.2 (Real.cos_le_one _))
  have l := e.trans_le (PathQubit.fits a (le_max_right _ _))
  refine ⟨A,fun m x t => (A.fits m x t).trans l,?_,f,p,?_⟩
  · have t := arccos_cos u (show usable L ≤ π by linarith)
    rw [e]
    rcases le_total w (cos (usable L)) with r|r
    · rw [max_eq_right r,min_eq_left (t.ge.trans (antitone_arccos r)),t]
    rw [max_eq_left r,min_eq_right ((antitone_arccos r).trans t.le)]
  · rw [A.information,f,e,cos_arccos (by linarith [b.1,le_max_left w (cos (usable L))])
      (max_le b.2 (Real.cos_le_one _)),noisyInfo]
    rcases le_total w (cos (usable L)) with r|r
    · rw [max_eq_right r,min_eq_right (by linarith [pow_le_pow_left₀ b.1 r 2] :
        1-cos (usable L)^2+w^2 ≤ 1)]
    rw [max_eq_left r,min_eq_left (by linarith [pow_le_pow_left₀ k r 2] :
      1 ≤ 1-cos (usable L)^2+w^2),sub_add_cancel]

theorem attain (a : 0 ≤ L) (b : w ∈ Set.Icc (0:ℝ) 1) :
    ∃ R : Source Interval 2, R.budget L ∧
      (∀ x, ent (w^2) ≤ R.entropy x) ∧ (∫ x, R.entropy x ∂balanced) = ent (w^2) ∧
      R.information balanced = noisyInfo w L ∧
      ∀ (T : Source Interval 2) (μ : Measure Interval) [IsProbabilityMeasure μ],
        T.budget L → ent (w^2) ≤ (∫ x, T.entropy x ∂μ) →
        T.information μ ≤ R.information balanced := by
  obtain ⟨A,h,_,f,_,g⟩ := tilt_optimum a b
  have k := A.inputs
  rw [f] at k
  exact ⟨A.path,h,k.2,k.1,g,fun T μ _ l q => (T.noisy μ l b.1 q).trans g.ge⟩

theorem pure_optimum (a : 0 ≤ L) :
    ∃ R : Source Interval 2, R.budget L ∧ (∀ x, R.entropy x = 0) ∧
      R.information balanced = pairInfo (cos (usable L)) ∧
      ∀ (T : Source Interval 2) (μ : Measure Interval) [IsProbabilityMeasure μ],
        T.budget L → T.information μ ≤ R.information balanced := by
  obtain ⟨A,h,_,_,e,g⟩ := tilt_optimum a (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  obtain ⟨u,v⟩ := capped a
  rw [noisyInfo,zero_pow (by decide : 2 ≠ 0),add_zero,min_eq_right (square_range _).2,
    ent_zero,sub_zero,endpoint u v] at g
  refine ⟨A.path,h,?_,g,fun T μ _ l => (T.qubit μ l).trans g.ge⟩
  intro x
  rw [Source.entropy,state_entropy (A.path.ps x) (A.path.tr x),A.altitude,e rfl,
    zero_mul,zero_pow (by decide : 2 ≠ 0),ent_zero]

end
end PathMoments
