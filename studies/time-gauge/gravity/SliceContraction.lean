import SliceMixedEnergy

/-! # Recover the sharp contraction without an energy domain assumption -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace GroupLaw
open MeasureTheory Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {W R Y : Op E} {c δ r t a b : ℝ} {x y : E}

/-- Iterating the two-scale inequality sharpens 2 to 1 without assuming
that the forward or reverse pulse preserves any energy domain. -/
theorem Balanced.iterate (hu : GroupLaw U) (hl : Lower U c)
    (hb : Balanced U c W R) (hi : W * R = 1) (n : ℕ) :
    ∀ x : ↥(domain U), ∀ δ > 0,
      (n:ℝ) * avgForm U c (W x.val) δ ≤ ((n:ℝ)+1) * form U c x := by
  induction n with
  | zero =>
    intro x δ _
    simpa [form,sub_nonneg] using hl x
  | succ n ih =>
    intro x δ hδ
    let d := (n:ℝ) + 1
    let Q := avgForm U c (W x.val) δ
    have h (η : ℝ) (hη : 0 < η) :
        d * Q + n * avgForm U c x.val η ≤ d * (2 * form U c x) := by
      have hx : Tendsto (fun ε => W (orbitAverage U (R x.val) ε))
          (𝓝[>] 0) (𝓝 x.val) := by
        have he := (W.continuous.tendsto (R x.val)).comp
          (orbitAverage_tendsto U hu.joint hu.zero (R x.val))
        rwa [← ContinuousLinearMap.mul_apply,hi,ContinuousLinearMap.one_apply] at he
      have hg := (hu.avgForm_continuous c η).continuousAt.tendsto.comp hx
      apply le_of_tendsto ((hg.const_mul (n:ℝ)).const_add (d * Q))
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have ha := ih (hu.avg (R x.val) ε) η hη
      change (n:ℝ) * avgForm U c (W (orbitAverage U (R x.val) ε)) η ≤
        d * form U c (hu.avg (R x.val) ε) at ha
      rw [← hu.avgForm_eq] at ha
      have hh := mul_le_mul_of_nonneg_left (hb x δ hδ ε hε)
        (show 0 ≤ d by dsimp [d]; positivity)
      rw [mul_add] at hh
      exact (add_le_add le_rfl ha).trans hh
    have h' := le_of_tendsto (((hu.avgForm_tendsto c x).const_mul (n:ℝ)).const_add (d * Q))
      (eventually_mem_nhdsWithin.mono fun η hη => h η hη)
    rw [Nat.cast_succ]
    dsimp [d,Q] at h'
    linarith

theorem Balanced.contraction (hu : GroupLaw U) (hl : Lower U c)
    (hb : Balanced U c W R) (hi : W * R = 1) (x : ↥(domain U)) (hδ : 0 < δ) :
    avgForm U c (W x.val) δ ≤ form U c x := by
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (form U c x / (avgForm U c (W x.val) δ - form U c x))
  have he := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  linarith [hb.iterate hu hl hi n x δ hδ]
#print axioms Balanced.iterate
#print axioms Balanced.contraction

end GroupLaw

end ADM.Slice
