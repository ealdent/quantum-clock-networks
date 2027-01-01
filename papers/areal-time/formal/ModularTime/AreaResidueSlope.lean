import ModularTime.AreaResidueCorner

/-! Uniform lower tangent with explicit quadratic error, matching the
one-sided derivative attained by the diagonal family. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.PhaseLattice
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {s r e : ℝ} {n : ℕ}

theorem first_support (he : e ∈ Icc (0:ℝ) 1) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    2-e+e*(s+r)/2+(√s-√r)^2/2 ≤ s+r+(2-e)*max (1-√(s*r)) 0 := by
  have hd : 0 ≤ 2-e := by linarith only [he.2]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) hd))
  rw [sqrt_mul hs]
  have h := mul_nonneg (sub_nonneg.mpr he.2) (sq_nonneg (√s-√r))
  rw [sub_sq,sq_sqrt hs,sq_sqrt hr] at h ⊢
  linarith only [h]

theorem second_support (he : e ∈ Icc (0:ℝ) 1) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    e*(endpt-(s+r)/2)-e/(2*√2)*(s-r) ≤
      (2-e)*max (1-√(s*(r+(2-e)))) 0 := by
  have hp := he.1
  have hd : 0 ≤ 2-e := by linarith only [he.2]
  have hu : e/√2 ≤ 2-e := by
    apply le_trans _ (show 1 ≤ 2-e by linarith only [he.2])
    rw [div_le_iff₀ (by positivity)]
    have hl := end_range.1
    unfold endpt at hl
    linarith only [he.2,hl]
  have hh := touch hs (add_nonneg hr hd)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (le_max_right _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  field_simp
  have ht := mul_le_mul_of_nonneg_left hh hp
  have hz := mul_nonneg (sq_nonneg e) end_range.1.le
  unfold endpt at ht hz ⊢
  linarith only [ht,hz,congrArg (fun x => e*x) (sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

theorem lower_line (he : e ∈ Icc (0:ℝ) 1) (h : Ready s r (2-e) n) :
    line e-e^2 ≤ price s r (2-e) n := by
  have h₁ := first_support he h.pos.le h.residue.1
  have h₂ := second_support he h.pos.le h.residue.1
  have h₃ := penalty he.1 ⟨h.pos.le,h.cap⟩
    (show r ∈ Icc (0:ℝ) 2 from ⟨h.residue.1,by linarith only [he.1,h.residue.2]⟩)
  unfold line
  linarith only [first_two h,h₁,h₂,h₃]

theorem corner (he : e ∈ Icc (0:ℝ) 1) :
    (∀ s r n, Ready s r (2-e) n → line e-e^2 ≤ price s r (2-e) n) ∧
    ∃ s, Ready s s (2-e) 1 ∧ price s s (2-e) 1 ≤ line e+e^2 := by
  obtain ⟨h₁,h₂⟩ := trial he
  exact ⟨fun _ _ _ h => lower_line he h,
    ⟨_,h₁,h₂.le.trans (by linarith only [sq_nonneg e])⟩⟩

end ModularTime.Gowdy.HistoryReader.PhaseLattice
