import Formal.ClockOnsetControl

/-!
Choose the step from the known frequency list and window alone. A short step keeps the phases distinct without any assumption of rational independence.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open Density Storage
variable {Λ : Finset ℝ} {h : ℝ} {p : ℝ → ℝ}

theorem no_alias (v : 0 < h) (g : ∀ i ∈ Λ, |i| * h < Real.pi) : Separated Λ h := by
  have r (i : ℝ) (s : i ∈ Λ) :
      -Real.pi < ((↑(i*h):ℂ) * Complex.I).im ∧
      ((↑(i*h):ℂ) * Complex.I).im ≤ Real.pi := by
    have t := g i s
    rw [← abs_of_pos v,← abs_mul] at t
    simpa using And.intro (abs_lt.mp t).1 (abs_lt.mp t).2.le
  intro i x j y z
  have k := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (r i x).1 (r i x).2 (r j y).1 (r j y).2 z
  exact mul_right_cancel₀ v.ne'
    (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero k))

theorem spacing (Λ : Finset ℝ) (K : ℕ) {x y : ℝ} (j : x < y) :
    ∃ h : ℝ, 0 < h ∧ Separated Λ h ∧ ∀ m < K, point x h m ∈ Set.Ico x y := by
  let r := (∑ i ∈ Λ, |i|) + 1
  have d : 0 < r := add_pos_of_nonneg_of_pos (sum_nonneg (fun _ _ => abs_nonneg _)) one_pos
  have k : 0 < ((K:ℝ)+1) := by positivity
  let h := min (Real.pi/r) ((y-x)/((K:ℝ)+1))
  have v : 0 < h := lt_min (div_pos Real.pi_pos d) (div_pos (sub_pos.mpr j) k)
  refine ⟨h,v,no_alias v ?_,?_⟩
  · intro i u
    have g : |i| < r := lt_add_of_le_of_pos
      (single_le_sum (fun z _ => abs_nonneg z) u) one_pos
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_left g v).trans_le ((le_div_iff₀ d).mp (min_le_left _ _))
  intro m b
  have t : (m:ℝ) < (K:ℝ) := by exact_mod_cast b
  have l := (mul_lt_mul_of_pos_left (lt_trans t (lt_add_one _)) v).trans_le
    ((le_div_iff₀ k).mp (min_le_right (Real.pi/r) ((y-x)/((K:ℝ)+1))))
  rw [point,Set.mem_Ico]
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

end ClockNetwork.Onset
