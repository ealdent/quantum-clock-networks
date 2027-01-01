import TensorCubicWindow
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # A uniform two-frequency test for separated conformal times

When the frequency step lies in a fixed compact interval of small positive
steps, the two endpoint phases cannot cancel at both frequencies.
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Shell
open Flow.DeSitter Window
set_option maxHeartbeats 850000

private theorem phase_step_ne {c s t D d : ℝ} (he : eta c s ≠ eta c t)
    (hD : 0 < D) (hπ : 4 * max |eta c s| |eta c t| < Real.pi * D)
    (hd : d ∈ Set.Icc (1/(3*D)) (4/D)) :
    oscillation c d t ≠ oscillation c d s := by
  have hp : 0 < d := lt_of_lt_of_le (by positivity) hd.1
  have band (a : ℝ) (ha : |a| ≤ max |eta c s| |eta c t|) :
      -Real.pi < ((↑(d*a) : ℂ)*Complex.I).im ∧
      ((↑(d*a) : ℂ)*Complex.I).im ≤ Real.pi := by
    have h : |d * a| < Real.pi := by
      rw [abs_mul,abs_of_pos hp]
      calc
        _ ≤ 4 / D * max |eta c s| |eta c t| :=
          mul_le_mul hd.2 ha (abs_nonneg _) (by positivity)
        _ < _ := by rwa [div_mul_eq_mul_div,div_lt_iff₀ hD]
    simpa using And.intro (abs_lt.mp h).1 (abs_lt.mp h).2.le
  obtain ⟨lt,ut⟩ := band _ (le_max_right _ _)
  obtain ⟨ls,us⟩ := band _ (le_max_left _ _)
  intro eq
  have e := Complex.exp_inj_of_neg_pi_lt_of_le_pi lt ut ls us eq
  exact he.symm (mul_left_cancel₀ hp.ne' (by simpa using congrArg Complex.im e))

private theorem phase_triangle (c s t S T : ℝ) (A B : ℂ) :
    ‖A‖ * ‖oscillation c (T-S) t - oscillation c (T-S) s‖ ≤
      ‖A * oscillation c T t - B * oscillation c T s‖ +
      ‖A * oscillation c S t - B * oscillation c S s‖ := by
  have step (r : ℝ) :
      oscillation c T r = oscillation c S r * oscillation c (T-S) r := by
    unfold Window.oscillation
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  let Z (x : ℝ) := A * oscillation c x t - B * oscillation c x s
  have eq : Z T - Z S * oscillation c (T-S) s =
      A * oscillation c S t * (oscillation c (T-S) t - oscillation c (T-S) s) := by
    unfold Z
    rw [step t,step s]
    ring
  have h := norm_sub_le (Z T) (Z S * oscillation c (T-S) s)
  rw [eq,norm_mul,norm_mul,oscillation_norm,mul_one,norm_mul,oscillation_norm,mul_one] at h
  exact h

/-- A fixed positive threshold works for all initial frequencies and all
steps in the prescribed band, even for equal endpoint moduli. -/
theorem phase_pair (c s t : ℝ) (he : eta c s ≠ eta c t) (A B : ℂ)
    (hne : A ≠ 0 ∨ B ≠ 0) {D : ℝ} (hD : 0 < D)
    (hπ : 4 * max |eta c s| |eta c t| < Real.pi * D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S T : ℝ, T-S ∈ Set.Icc (1/(3*D)) (4/D) →
      δ ≤ ‖A * oscillation c S t - B * oscillation c S s‖ ∨
      δ ≤ ‖A * oscillation c T t - B * oscillation c T s‖ := by
  by_cases ha : A = 0
  · refine ⟨‖B‖,norm_pos_iff.mpr (hne.resolve_left (not_not.mpr ha)),fun S _ _ => .inl ?_⟩
    simp [ha,oscillation_norm]
  have hc : Continuous (fun d : ℝ => ‖oscillation c d t - oscillation c d s‖) := by
    unfold Window.oscillation
    fun_prop
  have hi : 1/(3*D) ≤ 4/D := by
    rw [div_le_div_iff₀ (by positivity) hD]
    linarith
  obtain ⟨d,hd,hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hi) hc.continuousOn
  have hg := norm_pos_iff.mpr (sub_ne_zero.mpr (phase_step_ne he hD hπ hd))
  refine ⟨‖A‖ * ‖oscillation c d t - oscillation c d s‖ / 2,
    half_pos (mul_pos (norm_pos_iff.mpr ha) hg),fun S T h => ?_⟩
  have low := (mul_le_mul_of_nonneg_left (hm h) (norm_nonneg A)).trans
    (phase_triangle c s t S T A B)
  by_contra! both
  linarith

#print axioms phase_pair

end ADM.Quantum.HJ.TensorCubic.Shell
