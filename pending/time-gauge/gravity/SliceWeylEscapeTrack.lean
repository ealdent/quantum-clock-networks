import SliceWeylEscapeFloor

/-! # Testing a relative phase with an arbitrary common time-dependent phase. -/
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

/-- One common phase may vary arbitrarily from instant to instant. -/
def Tracks (T d : ℝ) (v w : Space) (z : ℝ → ℂ) (b : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) T, ‖defect v z t‖ ≤ b ∧
    ‖defect w (fun s => z s * tone d s) t‖ ≤ b

def Forbidden (d : ℝ) :=
  ∀ μ ν : Occ, ¬ HasZero μ → ¬ HasZero ν → charge μ = 0 → charge ν = 0 →
    total ν - total μ ≠ d

variable {d : ℝ} {z : ℝ → ℂ}

theorem unit_forbidden : Forbidden 1 :=
  fun _ _ _ _ hμ hν => Parity.gap_ne_one hν hμ

theorem Forbidden.neg (h : Forbidden d) : Forbidden (-d) := by
  intro μ ν hμ hν hq hr he
  exact h ν μ hν hμ hr hq (by linarith)

theorem Forbidden.missing (h : Forbidden d) (hμ : ¬ HasZero μ) (hq : charge μ = 0) :
    Missing (total μ+d) := by
  intro ν hν hr he
  exact h μ ν hμ hν hq hr (by linarith)

theorem tone_add (E d t : ℝ) : tone (E+d) t = tone E t * tone d t := by
  simp only [tone,add_mul,neg_add,phase_add]

theorem Tracks.symm (h : Tracks T d v w z b) :
    Tracks T (-d) w v (fun t => z t * tone d t) b := by
  intro t ht
  refine ⟨(h t ht).2,?_⟩
  simpa only [defect,mul_assoc,← tone_add,add_neg_cancel,
    show ∀ t, tone 0 t = 1 by simp [tone,phase],mul_one] using (h t ht).1

theorem Tracks.bound (h : Tracks T d v w z b) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hn : incl v μ ≠ 0) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    ‖defect w (tone (total μ+d)) t‖ ≤ 2 * b / ‖incl v μ‖ := by
  have h1 := (coeff_le (defect v z t) μ).trans (h t ht).1
  rw [entry,norm_mul] at h1
  have h2 := (h t ht).2
  have hl : ‖incl v μ‖ ≤ 1 := (coeff_le v μ).trans hv.le
  have hb := (norm_nonneg _).trans h2
  rw [le_div_iff₀ (norm_pos_iff.mpr hn)]
  have e : defect w (tone (total μ + d)) t =
      defect w (fun s => z s * tone d s) t -
        ((tone (total μ) t - z t) * tone d t) • w := by
    simp only [defect,tone_add,sub_mul,sub_smul]
    abel
  rw [e]
  refine le_trans (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)) ?_
  rw [norm_smul,norm_mul,show ‖tone d t‖ = 1 from phase_norm _,hw,mul_one,mul_one,add_mul]
  change _ + ‖phase (-(total μ * t)) - z t‖ * ‖incl v μ‖ ≤ _
  linarith only [mul_le_of_le_one_right hb hl,h1,mul_le_mul_of_nonneg_right h2
    (norm_nonneg (incl v μ))]
#print axioms unit_forbidden
#print axioms Forbidden.neg
#print axioms Forbidden.missing
#print axioms tone_add
#print axioms Tracks.symm
#print axioms Tracks.bound

end Tidal.Fock.Escape

end ADM.Slice
