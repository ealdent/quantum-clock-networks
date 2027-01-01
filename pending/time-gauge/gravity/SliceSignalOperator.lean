import SliceSignalRead

/-! # The fixed spatial contractions as bounded metric operators -/
noncomputable section
namespace ADM.Slice.Signal
open Filter Set Pair
open scoped Topology InnerProductSpace
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Homogeneous (reading signal scaleSquared scale_exact reading_exact
  initialSpeed line_eq spatial_eq)
open Quantum.Motion (Launch)
open Quantum.Motion.Readout (pointer speed speed_pos)
open Quantum.TorusModuli (basis matrix)
open TorusSpace (R eval avg avg_one)
open Fiber (clipped clipped_eq clipped_mem covSignal cov_cont cov_bound segment_field segment_block)
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1600000

variable {s c a T ε p r t : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

open Shift (H realSymbol translated multiplier)
open scoped BoundedContinuousFunction

theorem mix_cont (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (C : Tensor ℝ) :
    Continuous (mix b γ T x C) := by
  unfold mix
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun k _ =>
    continuous_const.mul (cov_cont b (segment q) x (some i) (some k))

theorem clip_bound (hT : 0 ≤ T) {f : ℝ → ℝ} (hc : Continuous f)
    (he : ∀ r, f (clipped T r) = f r) : ∃ D : ℝ, ∀ r, |f r| ≤ D := by
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨D, fun r => by simpa only [he,Real.norm_eq_abs] using hD _ (clipped_mem hT r)⟩

theorem mix_bound (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (C : Tensor ℝ) :
    ∃ D : ℝ, ∀ r, |mix b γ T x C r| ≤ D := by
  refine clip_bound q.segment.time (mix_cont q b x C) fun r => ?_
  simp only [mix,covSignal,clipped_eq (abs_le.mpr (clipped_mem q.segment.time r))]

/-- Act with a time-independent meter on the translated packet, or
equivalently with this Heisenberg observable on the original packet. -/
def combine (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (C : Tensor ℝ)
    (t : ℝ) : Op H :=
  Shift.view t (mix b γ T x C) (mix_cont q b x C) (mix_bound q b x C)

/-- Exactly a finite linear combination in the physical block, using the
same sampled point x and the same component weights for every t and y. -/
theorem combine_eq (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (C : Tensor ℝ)
    (t : ℝ) (y : X) :
    combine q b x C t = ∑ i : I, ∑ k : I, C i k •
      segment_block b (segment q) x t y (some i) (some k) := by
  simp only [combine, Fiber.segment_metric_entry, Shift.view_multiplier, ← Complex.coe_smul,
    ← map_smul, ← map_sum]
  apply congrArg multiplier
  apply BoundedContinuousFunction.ext
  intro η
  simp [Shift.translated_apply, Shift.realSymbol_apply, mix, BoundedContinuousFunction.sum_apply,
    BoundedContinuousFunction.smul_apply]

theorem combine_local (q : Launch u a j p T ε γ) (b : Gauge u) (x : X)
    (C : Tensor ℝ) (t : ℝ) :
    LocalRead (jointReads (segment_field b (segment q) x) (segment_block b (segment q) x))
      t (fun _ => combine q b x C t) := by
  intro y _ B h
  rw [combine_eq q b x C t y]
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun k _ =>
    (h (.inr (some i,some k))).smul_left (C i k)

theorem combine_fits (q : Launch u a j p T ε γ) (b : Gauge u) (x : X)
    (C : Tensor ℝ) (ht : |t| ≤ T) :
    Fits (segment_field b (segment q) x) (segment_block b (segment q) x) t
      (combine q b x C t) :=
  ⟨Fiber.segment_onBox b (segment q) x t,
    ⟨_,Fiber.segment_graphLaw b (segment q) x ht⟩,
    Fiber.realized_constant (combine_local q b x C t)⟩

theorem combine_self (q : Launch u a j p T ε γ) (b : Gauge u) (x : X)
    (C : Tensor ℝ) (t : ℝ) : IsSelfAdjoint (combine q b x C t) :=
  Shift.view_selfAdjoint _ _ _ _

theorem combine_commute (q : Launch u a j p T ε γ) (b : Gauge u) (x : X)
    (C D : Tensor ℝ) (r t : ℝ) : Commute (combine q b x C r) (combine q b x D t) :=
  Shift.view_commute _ _ _ _ _ _ _ _

/-- Faithfulness gives a lower bound without taking any packet limit. -/
theorem view_lower (f : ℝ → ℝ) (hf : Continuous f) (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C)
    (r t : ℝ) :
    |f t - f r| ≤ ‖Shift.view t f hf hb - Shift.view r f hf hb‖ := by
  rw [Shift.view_multiplier,Shift.view_multiplier,← map_sub,Shift.multiplier_norm]
  have he := (translated t (realSymbol f hf hb) -
    translated r (realSymbol f hf hb)).norm_coe_le_norm 0
  simpa only [BoundedContinuousFunction.sub_apply,Shift.translated_apply,
    Shift.realSymbol_apply,zero_add,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using he

theorem combine_gap (q : Launch u a j p T ε γ) (b : Gauge u) (x : X)
    (hr : |r| ≤ T) (ht : |t| ≤ T) (hrt : r ≤ t) :
    rate u a T j p * (t-r) ≤ ‖combine q b x (ruler a j) t - combine q b x (ruler a j) r‖ :=
  (mix_rate q b x hr ht hrt).trans ((le_abs_self _).trans (view_lower _ _ _ r t))

theorem combine_ne (q : Launch u a j p T ε γ) (b : Gauge u) (x : X)
    (hr : |r| ≤ T) (ht : |t| ≤ T) (hrt : r < t) :
    combine q b x (ruler a j) r ≠ combine q b x (ruler a j) t := by
  intro he
  have h := (mul_pos (rate_pos q) (sub_pos.mpr hrt)).trans_le (combine_gap q b x hr ht hrt.le)
  rw [he,sub_self,norm_zero] at h
  exact lt_irrefl _ h

#print axioms combine_eq
#print axioms combine_local
#print axioms combine_fits
#print axioms combine_gap
#print axioms combine_ne

end ADM.Slice.Signal
