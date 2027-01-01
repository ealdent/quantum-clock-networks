import WeightOrderGeometry
import WeightOrderQuotient

/-! # Obstruction from the pointwise order on smooth geometries

Only one extra inequality beyond positivity on Hermitian squares is needed.
The obstruction uses two spatial constraint images and no Hamiltonian equation.
-/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ OrderTest
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

variable {G : L → Prop} {r : L → ℝ} {ℓ : ↥(domain G) →ₗ[ℂ] ℂ}

/-- Product of the two integrals minus one. -/
def gap (hv : G metric.v) (hw : G metric.w) : domain G :=
  times (label hv) (label hw) - unit G

theorem gap_nonnegative (hv : G metric.v) (hw : G metric.w) : Pointwise (gap hv hw) := by
  intro z
  refine ⟨_, sub_nonneg.mpr (volume_inverse_bound z),?_⟩
  change (times (label hv) (label hw)).val.val z - (unit G).val.val z = _
  rw [times_val,label_val,label_val,unit_val,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_one]

theorem TwoShifts.gap_value (hs : TwoShifts ℓ) (hv : G metric.v) (hw : G metric.w)
    (h : SquarePositive ℓ) : ℓ (gap hv hw) = -ℓ (unit G) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add]
  exact (congrArg ℓ (sub_add_cancel _ _)).trans (hs.volume_ideal hv h _)

/-- A single extra inequality is already incompatible with a nonzero state. -/
theorem order_zero_of_gap (hv : G metric.v) (hw : G metric.w) (hs : TwoShifts ℓ)
    (h : SquarePositive ℓ) (hg : 0 ≤ (ℓ (gap hv hw)).re) : ℓ = 0 := by
  obtain ⟨x,hx,ex⟩ := h (unit G)
  rw [square,unit_left] at ex
  rw [hs.gap_value hv hw h,ex,Complex.neg_re,Complex.ofReal_re] at hg
  apply h.unit_zero
  rw [ex,show x = 0 by linarith,Complex.ofReal_zero]

theorem order_zero (hv : G metric.v) (hw : G metric.w) (hs : TwoShifts ℓ)
    (ho : OrderPositive ℓ) : ℓ = 0 := by
  apply order_zero_of_gap hv hw hs ho.squares
  obtain ⟨x,hx,ex⟩ := ho _ (gap_nonnegative hv hw)
  rwa [ex,Complex.ofReal_re]

theorem no_normalized_order (hv : G metric.v) (hw : G metric.w) (hs : TwoShifts ℓ)
    (hn : ℓ (unit G) = 1) : ¬OrderPositive ℓ := by
  intro ho
  rw [order_zero hv hw hs ho] at hn
  exact zero_ne_one hn

/-- Separation of the two cones on any such domain admitting a normalized
square-positive solution. No degree bound on the putative squares is needed. -/
theorem TwoShifts.not_sum_squares (hs : TwoShifts ℓ) (hv : G metric.v) (hw : G metric.w)
    (h : SquarePositive ℓ) (hn : ℓ (unit G) = 1) {ι : Type} (s : Finset ι) (p : ι → domain G) :
    gap hv hw ≠ ∑ i ∈ s, square (p i) := by
  intro e
  have he := hs.gap_value hv hw h
  rw [e,map_sum,hn] at he
  have hnn : 0 ≤ ∑ i ∈ s, (ℓ (square (p i))).re := by
    refine Finset.sum_nonneg (fun i _ => ?_)
    obtain ⟨x,hx,ex⟩ := h (p i)
    rwa [ex,Complex.ofReal_re]
  have f := congrArg Complex.re he
  simp only [Complex.re_sum,Complex.neg_re,Complex.one_re] at f
  linarith

/-- The pointwise nonnegative test acts as minus the identity on the entire
algebraic image of any realization of the square norms. -/
theorem Realizes.gap_action {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {j : ↥(domain G) →ₗ[ℂ] K} (h : Realizes ℓ j) (hs : TwoShifts ℓ)
    (hv : G metric.v) (hw : G metric.w) (p : domain G) :
    j (times (gap hv hw) p) = -j p := by
  have e : times (gap hv hw) p = times (label hv) (times (label hw) p) - p := by
    apply OrderTest.ext
    intro z
    simp only [gap,times_val,Submodule.coe_sub,Pi.sub_apply,unit_val]
    ring
  apply eq_neg_of_add_eq_zero_left
  rw [e,← map_add]
  exact (congrArg j (sub_add_cancel _ _)).trans (h.volume_null hs hv _)

theorem Stable.gap_value (h : Stable G r) (hv : ∀ f : R, G (smearedVolume f))
    (hw : G metric.w) : evalAt h.consistent (gap (volume_label hv) hw) = -1 := by
  rw [(h.two_shifts hv).gap_value _ _ (evalAt_squares h.consistent)]
  exact congrArg Neg.neg (evalAt_seed h.consistent)

theorem Stable.not_order_positive (h : Stable G r) (hv : ∀ f : R, G (smearedVolume f))
    (hw : G metric.w) : ¬OrderPositive (evalAt h.consistent) :=
  no_normalized_order (volume_label hv) hw (h.two_shifts hv) (evalAt_seed h.consistent)

#print axioms gap_nonnegative
#print axioms TwoShifts.gap_value
#print axioms order_zero_of_gap
#print axioms order_zero
#print axioms no_normalized_order
#print axioms TwoShifts.not_sum_squares
#print axioms Realizes.gap_action
#print axioms Stable.gap_value
#print axioms Stable.not_order_positive
end ADM.Quantum.Weight
