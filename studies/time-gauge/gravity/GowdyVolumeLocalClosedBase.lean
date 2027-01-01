import GowdyHistoryShift
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Local primitives determined by their increments

The representative is recovered from an almost-everywhere increment
law at a single basepoint. For convergence of primitives, only values
of the left side converge pointwise, along one subsequence. The right
side only needs convergence of all its interval integrals.
-/
noncomputable section
namespace ADM.Gowdy.VolumeLocalClosed
open Filter Set MeasureTheory History
open scoped ENNReal
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def HasLocal (f h : ℝ → E) : Prop :=
  (∀ a b, IntervalIntegrable h volume a b) ∧
  ∃ u : ℝ → E, Continuous u ∧ u =ᵐ[volume] f ∧
    ∀ a b, u b - u a = ∫ t in a..b, h t

variable {f h : ℝ → E}

omit [CompleteSpace E] in
theorem from_point (hi : ∀ a b, IntervalIntegrable h volume a b) (a : ℝ)
    (he : ∀ᵐ b : ℝ, f b - f a = ∫ t in a..b, h t) : HasLocal f h := by
  let u := fun b => (∫ t in a..b, h t) + f a
  refine ⟨hi,u,(intervalIntegral.continuous_primitive hi a).add continuous_const,?_,?_⟩
  · filter_upwards [he] with b hb
    rw [show u b = _ + f a from rfl,← hb,sub_add_cancel]
  intro b c
  unfold u
  rw [add_sub_add_right_eq_sub,← intervalIntegral.integral_add_adjacent_intervals
    (hi a b) (hi b c),add_sub_cancel_left]

omit [CompleteSpace E] in
theorem local_limit {F H : ℕ → ℝ → E}
    (hi : ∀ a b, IntervalIntegrable h volume a b)
    (hh : ∀ n, HasLocal (F n) (H n))
    (hf : ∀ᵐ b : ℝ, Tendsto (fun n => F n b) atTop (𝓝 (f b)))
    (ht : ∀ a b, Tendsto (fun n => ∫ t in a..b, H n t) atTop (𝓝 (∫ t in a..b, h t))) :
    HasLocal f h := by
  choose u hu using fun n => (hh n).2
  have he : ∀ᵐ b : ℝ, ∀ n : ℕ, u n b = F n b :=
    ae_all_iff.mpr fun n => (hu n).2.1
  obtain ⟨a,ha,hfa⟩ := (he.and hf).exists
  apply from_point hi a
  filter_upwards [he,hf] with b hb hfb
  refine tendsto_nhds_unique (hfb.sub hfa) ((ht a b).congr' ?_)
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [← (hu n).2.2 a b,hb,ha]

omit [CompleteSpace E] in
theorem HasLocal.congr {f' h' : ℝ → E} (hx : HasLocal f h)
    (hf : f =ᵐ[volume] f') (hh : h =ᵐ[volume] h') : HasLocal f' h' := by
  obtain ⟨hi,u,hu,he,hd⟩ := hx
  refine ⟨fun a b => (hi a b).congr_ae ?_,u,hu,he.trans hf,fun a b => ?_⟩
  · exact hh.filter_mono (ae_mono Measure.restrict_le_self)
  rw [hd]
  exact intervalIntegral.integral_congr_ae (hh.mono fun _ ht _ => ht)

#print axioms HasLocal
#print axioms from_point
#print axioms local_limit
#print axioms HasLocal.congr

end ADM.Gowdy.VolumeLocalClosed
