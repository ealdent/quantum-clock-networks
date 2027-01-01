import SplitRepeatTriple
import SplitRepeatWitness

/-! # Failure of the ADM triple between fixed polynomial states -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM
open SplitWick.Wave.Cube (scale frame Frequency side)
variable {n : ℕ}

def excitation (r : ℕ) : State := (shiftTrace^[r]) 1

/-- A fixed pair among nine candidates, independent of the grid size.
The lower bound holds on a cofinal subsequence. -/
theorem fixed_pair :
    ∃ r s : ℕ, r+s=8 ∧ ∃ᶠ j in atTop,
      slope * (side j:ℝ)^5 / 2^8 ≤
        ‖Grid.gram (excitation r) (W.quantum j triple (excitation s))‖ := by
  refine witness (fun j => W.quantum j triple) (fun j => slope * (side j:ℝ)^5 / 2^8)
    8 1 1 (Eventually.frequently (Eventually.of_forall fun j => ?_))
  rw [←vact, ←tested,triple_test, Complex.norm_real, Real.norm_eq_abs]
  exact (show _ = slope * (side j:ℝ)^5 by ring).trans_le (le_abs_self _)

theorem unbounded_pair :
    ∃ r s : ℕ, r+s=8 ∧ ∀ b : ℝ, ∃ᶠ j in atTop,
      b < ‖Grid.gram (excitation r) (W.quantum j triple (excitation s))‖ := by
  obtain ⟨r,s,h,k⟩ := fixed_pair
  refine ⟨r,s,h,fun b => ?_⟩
  refine (k.and_eventually (triple_diverges.eventually (eventually_gt_atTop (b * 2^8)))).mono ?_
  rintro j ⟨u,v⟩
  apply lt_of_lt_of_le _ u
  simp only [triple_test,Complex.ofReal_re] at v
  exact (lt_div_iff₀ (by norm_num : (0:ℝ)<2^8)).mpr v

theorem no_matrix_limit (B : Wave.Form Frequency Slot) :
    ¬ Wave.Converges (fun j => W.quantum j triple) B := by
  intro h
  obtain ⟨r,s,_,hu⟩ := unbounded_pair
  let b := ‖B (excitation r) (excitation s)‖ + 1
  have he := (h (excitation r) (excitation s)).norm.eventually
    (gt_mem_nhds (show ‖B (excitation r) (excitation s)‖ < b by dsimp [b]; linarith))
  obtain ⟨j,h₁,h₂⟩ := ((hu b).and_eventually he).exists
  exact lt_asymm h₁ h₂

theorem not_safe : ¬ W.Safe triple := fun h => no_matrix_limit _ h.inside

#print axioms fixed_pair
#print axioms unbounded_pair
#print axioms no_matrix_limit
#print axioms not_safe

end ADM.Split.Repeat
