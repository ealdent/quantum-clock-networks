import SignatureFields

/-!
# Mixed normal brackets and their spatial target

For the coordinate Hessian k, put p = next k and q = prev k. The
two columns evaluated below are those of (M Kₖ)², where Kₖ acts
on real three-vectors by cross product with the k-th unit vector.
-/

noncomputable section
namespace ElectricSignature
open TorusSpace Electric FieldTest

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 550000

theorem slope_next (M : Mat) (k d i : Index) :
    slope d i (next k) ((normal M (probe k)).ev base) = axis d k * M i (prev k) := by
  rw [normal, Expr.ev_lin, slope_mix, slope_probe, slope_probe, slope_probe]
  fin_cases k <;> simp [next, prev, axis]

theorem slope_prev (M : Mat) (k d i : Index) :
    slope d i (prev k) ((normal M (probe k)).ev base) = -(axis d k * M i (next k)) := by
  rw [normal, Expr.ev_lin, slope_mix, slope_probe, slope_probe, slope_probe]
  fin_cases k <;> simp [next, prev, axis]

theorem bracket_next (M : Mat) (k i : Index) :
    value i (next k) (bracket M 1 (probe k) base) =
      M i (prev k) * M (next k) (prev k) - M i (next k) * M (prev k) (prev k) := by
  rw [bracket_unit, value_mix, linearized, linearized, linearized]
  simp only [slope_next]
  fin_cases k <;> simp [next, prev, axis] <;> ring

theorem bracket_prev (M : Mat) (k i : Index) :
    value i (prev k) (bracket M 1 (probe k) base) =
      M i (next k) * M (prev k) (next k) - M i (prev k) * M (next k) (next k) := by
  rw [bracket_unit, value_mix, linearized, linearized, linearized]
  simp only [slope_prev]
  fin_cases k <;> simp [next, prev, axis] <;> ring

private theorem next_ne (k : Index) : next k ≠ k := by fin_cases k <;> decide
private theorem next_ne_prev (k : Index) : next k ≠ prev k := by fin_cases k <;> decide

/-- Just these three tests at a single field, with the spatial generator
    in the same orientation as the other two commutators. -/
def Matches (M : Mat) (G : Field) : Prop :=
  ∀ k, (chart.spatial (raise G 1 (probe k))).ev base = bracket M 1 (probe k) base

/-- The proof needs only four entries per Hessian, all at the origin. -/
theorem necessary_entries {M : Mat} {G : Field}
    (h : ∀ k i a, value i a ((chart.spatial (raise G 1 (probe k))).ev base) =
      value i a (bracket M 1 (probe k) base)) : Tests M (atOrigin G) where
  left k := by
    have e := h k (next k) (next k)
    rw [spatial_entry, bracket_next] at e
    simpa only [axis, if_true, if_neg (next_ne k), mul_one, mul_zero, sub_zero, sq] using e
  right k := by
    have e := h k (prev k) (prev k)
    rw [spatial_entry, bracket_prev] at e
    simpa only [axis, if_true, if_neg (prev_ne k), mul_one, mul_zero, sub_zero, sq] using e
  transverse k := by
    have e := h k (next k) (prev k)
    rw [spatial_entry, bracket_prev] at e
    simp only [axis, if_neg (next_ne_prev k), if_neg (next_ne k), mul_zero, sub_zero] at e
    rw [mul_sub, mul_comm (M (next k) (next k)) (M (next k) (prev k))]
    exact e.symm
  longitudinal k := by
    have e := h k k (prev k)
    rw [spatial_entry, bracket_prev] at e
    simp only [axis, if_neg (prev_ne k).symm, if_true, mul_zero, mul_one, zero_sub] at e
    exact neg_injective (e.trans (neg_sub _ _).symm)

theorem necessary {M : Mat} {G : Field} (h : Matches M G) : Tests M (atOrigin G) :=
  necessary_entries fun k i a => congrArg (value i a) (h k)

/-- Even if the target spatial tensor is allowed arbitrary smooth spatial
    variation, its symmetric value at the origin has nonpositive determinant. -/
theorem determinant_obstruction {M : Mat} {G : Field} (h : Matches M G)
    (symQ : (atOrigin G).IsHermitian) : ∃ z : ℝ, (atOrigin G).det = -z ^ 2 :=
  determinant (necessary h) symQ

theorem field_no_go (M : Mat) (G : Field) (pos : (atOrigin G).PosDef) : ¬ Matches M G :=
  fun h => no_positive (necessary h) pos

#print axioms bracket_next
#print axioms bracket_prev
#print axioms necessary
#print axioms determinant_obstruction
#print axioms field_no_go
end ElectricSignature
