import SlicePhaseBase

/-! # Stability of small-time back-action under arbitrary unitary phases -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Filter Set Pair
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {Y W B : Op E}

theorem kick_pair_bound (hy : IsSelfAdjoint Y) (hw : IsSelfAdjoint W) (a b : ℝ) :
    ‖kick a Y * kick b W - kick b W * kick a Y‖ ≤
      |a| * |b| * ‖Y * W - W * Y‖ := by
  have he : ‖Y * kick b W - kick b W * Y‖ ≤ |b| * ‖Y*W-W*Y‖ := by
    rw [norm_sub_rev, norm_sub_rev (Y*W)]
    exact kick_commutator_bound hw b Y
  rw [mul_assoc]
  exact (kick_commutator_bound hy a _).trans
    (mul_le_mul_of_nonneg_left he (abs_nonneg _))

theorem kick_translate (hu : GroupLaw U) (Y : Op E) (t a : ℝ) :
    U (-t) * kick a Y * U t = kick a (U (-t) * Y * U t) := by
  have h : U (-t) * Y = (U (-t) * Y * U t) * U (-t) := by
    rw [mul_assoc (U (-t) * Y), ← hu.add, add_neg_cancel, hu.zero, mul_one]
  rw [kick_intertwine a h, mul_assoc, ← hu.add, neg_add_cancel, hu.zero, mul_one]

theorem quiet_pair (hu : GroupLaw U) (hy : IsSelfAdjoint Y) (hw : IsSelfAdjoint W)
    (hq : Quiet U Y W) (a b : ℝ) : Quiet U (kick a Y) (kick b W) := by
  unfold Quiet at hq ⊢
  have he := hq.const_mul (|b| * |a|)
  rw [mul_zero] at he
  apply squeeze_zero' _ _ he
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg (norm_nonneg _) (le_of_lt (show 0 < t from ht))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hu.kick_translate, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (kick_pair_bound hw ((hu.orbits hy).hermitian t) b a) (le_of_lt (show 0 < t from ht))

theorem quiet_kick (hu : GroupLaw U) (hy : IsSelfAdjoint Y)
    (hq : Quiet U Y Y) (a : ℝ) : Quiet U (kick a Y) (kick (-a) Y) :=
  hu.quiet_pair hy hy hq a (-a)

#print axioms kick_pair_bound
#print axioms kick_translate
#print axioms quiet_pair
#print axioms quiet_kick

end ADM.Slice.GroupLaw
