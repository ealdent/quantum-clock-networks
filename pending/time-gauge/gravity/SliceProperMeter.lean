import SliceProperReport
import SliceConfidenceUniversal

/-! # Calibration of any finite POVM without altering its effects -/
noncomputable section
namespace ADM.Slice.Proper
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
open Quantum.Motion (Launch)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Homogeneous (proper)
open Quantum.TorusAtlas.Homogeneous.Einstein (clockValue durations)
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1350000

variable {s c a p T ε t r : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

open Resolve Pair
variable {E ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {U : ℝ → Op E} {v : E} {d e : ℝ}

/-- A deterministic table applied to the same finite outcomes. -/
def relabel (f : ℝ → ℝ) (D : Detector ι E) : Detector ι E :=
  { D with value := f ∘ D.value }

@[simp] theorem relabel_effect (f : ℝ → ℝ) (D : Detector ι E) :
    (relabel f D).effect = D.effect := rfl

theorem relabel_success {d' t' : ℝ} (f : ℝ → ℝ) (D : Detector ι E) (x : E)
    (h : ∀ y : ℝ, |y-t| ≤ d → |f y-t'| ≤ d') :
    D.success d t x ≤ (relabel f D).success d' t' x := by
  refine D.event_mono (S := D.good d t) (T := (relabel f D).good d' t') ?_ x
  intro i hi
  exact ((relabel f D).mem_good).mpr (h _ (D.mem_good.mp hi))

/-- The state evolves by group parameter t. The target is signed normal
proper time relative to the marked center of this particular trajectory. -/
def Records (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (U : ℝ → Op E)
    (D : Detector ι E) (v : E) (T d e : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ T/4 → 1-e ≤ D.success d (τ b γ t) (U t v)

variable (q : Launch u a j p T ε γ) (b : Gauge u)
include q

theorem success_forward (D : Detector ι E) (x : E) (ht : |t| ≤ T) (d : ℝ) :
    D.success d t x ≤ (relabel (encode u γ T) D).success (fast c*d) (τ b γ t) x := by
  refine relabel_success _ D x fun y hy => ?_
  rw [← encode_exact q b ht]
  exact (encode_bound q y t).trans (mul_le_mul_of_nonneg_left hy (fast_pos u.branch).le)

theorem success_reverse (D : Detector ι E) (x : E) (ht : |t| ≤ T) (d : ℝ) :
    D.success d (τ b γ t) x ≤ (relabel (decode b γ T) D).success (d/slow c) t x := by
  refine relabel_success _ D x fun y hy => ?_
  calc
    _ = |decode b γ T y - decode b γ T (τ b γ t)| := by rw [decode_exact q b ht]
    _ ≤ _ := (decode_bound q b _ _).trans (div_le_div_of_nonneg_right hy (rates u.branch).1.le)

variable {D : Detector ι E}

theorem forward (h : Confidence.Reads U D v T d e) :
    Records b γ U (relabel (encode u γ T) D) v T (fast c*d) e :=
  fun t ht => (h t ht).trans (success_forward q b _ _ (ht.trans (by linarith [q.duration])) _)

theorem reverse (h : Records b γ U D v T d e) :
    Confidence.Reads U (relabel (decode b γ T) D) v T (d/slow c) e :=
  fun t ht => (h t ht).trans (success_reverse q b _ _ (ht.trans (by linarith [q.duration])) _)

/-- The number of outcomes must cover the actual proper duration. This part
requires neither unitarity nor an energy bound. -/
theorem record_count (h : Records b γ U D v T d e) (hd : 0 ≤ d) (he : e < 1) :
    slow c * (T/2) ≤ τ b γ (T/4) - τ b γ (-(T/4)) ∧
    τ b γ (T/4) - τ b γ (-(T/4)) ≤ Fintype.card ι * (2*d) := by
  have hl : -T ≤ -(T/4) := by linarith [q.duration]
  have hh : T/4 ≤ T := by linarith [q.duration]
  have hm : -(T/4) ≤ T/4 := by linarith [q.duration]
  have hv := (strict q b).monotoneOn (show -(T/4) ∈ Icc (-T) T from
    ⟨hl,hm.trans hh⟩) (show T/4 ∈ Icc (-T) T from ⟨hl.trans hm,hh⟩) hm
  constructor
  · have hb := (comparison q b (abs_le.mpr ⟨hl,hm.trans hh⟩)
      (abs_le.mpr ⟨hl.trans hm,hh⟩)).1
    rwa [abs_of_nonneg (sub_nonneg.mpr hm),abs_of_nonneg (sub_nonneg.mpr hv),
      show T/4 - -(T/4) = T/2 by ring] at hb
  apply D.interval_count hd hv
  intro y hy
  obtain ⟨t,ht,rfl⟩ := onto q b hl hh hm hy
  exact ⟨U t v,(sub_pos.mpr he).trans_le (h t (abs_le.mpr ht))⟩

#print axioms relabel_success
#print axioms forward
#print axioms reverse
#print axioms record_count
end ADM.Slice.Proper
