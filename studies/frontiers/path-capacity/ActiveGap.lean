import Frontiers.path_capacity.extensions.AngularDecision

/-! If no entry carrying the label spans exactly π, finite dimension provides a strictly better comparison factor. The rescaled matrix is used only to choose the test, leaving the physical evolution unchanged. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead

variable (C : Clock d)

def scale (r : ℝ) : Clock d := { C with energy := fun i => r*C.energy i }

theorem quiet_scale (r : ℝ) {P} (h : C.quiet P) : (scale C r).quiet P := by
  intro i j k
  exact h _ _ fun u => k (congrArg (r*·) u)

theorem floor_gap (P : CMat (Fin d))
    (h : ∀ i j, P i j ≠ 0 → π < |C.energy i - C.energy j|) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ i j, P i j ≠ 0 → π ≤ |(scale C r).energy i - (scale C r).energy j| := by
  classical
  let S := univ.filter fun p : Fin d × Fin d => P p.1 p.2 ≠ 0
  rcases S.eq_empty_or_nonempty with a|a
  · refine ⟨1/2,by norm_num,by norm_num,fun i j k => ?_⟩
    have v : (i,j) ∈ S := mem_filter.mpr ⟨mem_univ _,k⟩
    rw [a] at v
    exact (notMem_empty _ v).elim
  let f (p : Fin d × Fin d) := |C.energy p.1 - C.energy p.2|
  obtain ⟨p,e,m⟩ := S.exists_min_image f a
  have w : π < f p := h _ _ (mem_filter.mp e).2
  have g := pi_pos.trans w
  refine ⟨π/f p,div_pos pi_pos g,(div_lt_one g).mpr w,fun i j k => ?_⟩
  have t := m (i,j) (mem_filter.mpr ⟨mem_univ _,k⟩)
  simp only [scale,← mul_sub,abs_mul,abs_of_pos (div_pos pi_pos g)]
  exact (div_mul_cancel₀ _ g.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left t (div_pos pi_pos g).le)

theorem rescale {r : ℝ} (hr : 0 < r) (q : r ≤ 1) (A P : CMat (Fin d))
    (h : ∀ i j, P i j ≠ 0 → π ≤ |(scale C r).energy i - (scale C r).energy j|)
    (t : ℝ) :
    value (span C t (probe C A)) P = r * value (span C t (probe (scale C r) A)) P := by
  have m : value (span C t (probe C A)) P =
      value (r • span C t (probe (scale C r) A)) P := by
    apply inside
    intro i j k
    have b := h j i k
    rw [abs_sub_comm] at b
    simp only [scale,← mul_sub] at b
    have eq : taper (C.energy i - C.energy j) = r*taper (r*(C.energy i-C.energy j)) := by
      have a := b
      rw [abs_mul,abs_of_pos hr] at a
      have u := a.trans (mul_le_of_le_one_left (abs_nonneg _) q)
      apply mul_left_cancel₀ (abs_pos.mp (pi_pos.trans_le u))
      rw [invert u,← mul_assoc,mul_comm _ r,invert b]
    simp only [span,Matrix.smul_apply,Matrix.sub_apply,evolve_cell,probe,Matrix.of_apply,
      scale,← mul_sub,Complex.real_smul]
    rw [eq,Complex.ofReal_mul]
    ring
  rw [m]
  simp only [value,smul_mul_assoc,trace_smul,Complex.smul_re,smul_eq_mul]

end
end DateBit
