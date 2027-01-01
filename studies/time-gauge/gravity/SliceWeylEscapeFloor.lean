import SliceWeylEscapeWindow
import SliceWeylLow

/-! # Missing frequencies cannot be simulated by a neutral state on a fixed time window. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Escape
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open MeasureTheory
open scoped InnerProduct Real
variable {a E T b : ℝ} {μ ν : Occ} {v w : Space}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200

def Missing (E : ℝ) : Prop := ∀ μ : Occ, ¬ HasZero μ → charge μ = 0 → total μ ≠ E

theorem trial_floor (hT : 0 < T) (he : Missing E) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : Occ, ¬ HasZero μ → charge μ = 0 →
      c ≤ trial T (total μ - E) := by
  classical
  let s := (Low.finite (E + 2/T)).toFinset.filter (fun μ => charge μ = 0)
  let r := insert T (s.image fun μ => trial T (total μ - E))
  have h : r.Nonempty := ⟨T,Finset.mem_insert_self _ _⟩
  refine ⟨r.min' h,?_,?_⟩
  · have hm := r.min'_mem h
    rcases Finset.mem_insert.mp hm with h0|h1
    · exact h0.symm ▸ hT
    obtain ⟨μ,hμ,hc⟩ := Finset.mem_image.mp h1
    obtain ⟨hl,hq⟩ := Finset.mem_filter.mp hμ
    have ha := (Low.finite _).mem_toFinset.mp hl
    rw [← hc]
    exact trial_pos hT (sub_ne_zero.mpr (he μ ha.1 hq))
  · intro μ hm hq
    rcases le_or_gt (total μ) (E+2/T) with hl|hl
    · have hs : μ ∈ s := Finset.mem_filter.mpr
        ⟨(Low.finite _).mem_toFinset.mpr ⟨hm,hl⟩,hq⟩
      exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs))
    · exact (Finset.min'_le r T (Finset.mem_insert_self _ _)).trans
        (trial_high hT (by linarith))

theorem mismatch (hT : 0 < T) (he : Missing E) :
    ∃ d : ℝ, 0 < d ∧ ∀ v : Space, toAmbient v ∈ neutral → ‖v‖ = 1 →
      ∀ b : ℝ, (∀ t ∈ Icc (0:ℝ) T, ‖defect v (tone E) t‖ ≤ b) → d ≤ b := by
  obtain ⟨c,hc,hl⟩ := trial_floor hT he
  refine ⟨Real.sqrt (c / T),Real.sqrt_pos.mpr (div_pos hc hT),?_⟩
  intro v hv hu b h
  have hb := (norm_nonneg _).trans (h 0 ⟨le_rfl,hT.le⟩)
  rw [Real.sqrt_le_iff]
  refine ⟨hb,(div_le_iff₀' hT).mpr ?_⟩
  have hm := (mass_sum v).mul_left c
  rw [hu,one_pow,mul_one] at hm
  refine le_of_tendsto hm (Eventually.of_forall ?_)
  intro s
  apply le_trans _ (window_le v hT h s)
  refine Finset.sum_le_sum fun μ _ => ?_
  by_cases hn : incl v μ = 0
  · rw [energyMass,hn]; simp
  obtain ⟨hz,hq⟩ := support hv hn
  exact mul_le_mul_of_nonneg_right (hl μ hz hq) (mass_nonneg _ _)
#print axioms trial_floor
#print axioms mismatch

end Tidal.Fock.Escape

end ADM.Slice
