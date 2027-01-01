import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A finite menu cannot contain the orbit of a nonzero phase-sensitive
coordinate. The estimate does not require a consistent permutation of
the menu, even between two coordinates. -/
noncomputable section
namespace ClockFlow.Static
open Real
variable {S : Type*} [Fintype S] {ε : ℝ}

def phase (x : ℝ) := Complex.exp ((x : ℂ)*Complex.I)

def sample (m j : ℕ) : ℝ := arccos (2*(j:ℝ)/m - 1)

theorem sample_re {m j : ℕ} (p : 0 < m) (h : j ≤ m) :
    (phase (sample m j)).re = 2*(j:ℝ)/m - 1 := by
  have mp : (0:ℝ) < m := by exact_mod_cast p
  have jq : (j:ℝ) ≤ m := by exact_mod_cast h
  rw [phase, Complex.exp_ofReal_mul_I_re, sample, cos_arccos]
  · linarith [show (0:ℝ) ≤ 2*(j:ℝ)/m by positivity]
  · rw [sub_le_iff_le_add,div_le_iff₀ mp]
    linarith

theorem spacing {m : ℕ} {j k : Fin (m+1)} (p : 0 < m) (ne : j ≠ k) :
    2 ≤ (m:ℝ) * ‖phase (sample m j) - phase (sample m k)‖ := by
  have mp : (0:ℝ) < m := by exact_mod_cast p
  have low := Complex.abs_re_le_norm (phase (sample m j) - phase (sample m k))
  rw [Complex.sub_re,sample_re p (Nat.le_of_lt_succ j.isLt),
    sample_re p (Nat.le_of_lt_succ k.isLt)] at low
  have a := mul_le_mul_of_nonneg_left ((le_abs_self _).trans low) mp.le
  have b := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans low) mp.le
  field_simp at a b
  rcases lt_or_gt_of_ne ne with l|l
  · have r : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt l
    linarith
  · have r : (k.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt l
    linarith

theorem finite_orbit (c : ℂ) (v : S → ℂ)
    (cover : ∀ x : ℝ, ∃ s, ‖c * phase x - v s‖ ≤ ε) :
    ‖c‖ ≤ Fintype.card S * ε := by
  let m := Fintype.card S
  obtain ⟨u,_⟩ := cover 0
  have p : 0 < m := Fintype.card_pos_iff.mpr ⟨u⟩
  choose a ha using fun j : Fin (m+1) => cover (sample m j)
  obtain ⟨j,k,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt a
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self m)
  have h := norm_sub_le_norm_sub_add_norm_sub (c * phase (sample m j)) (v (a k))
    (c * phase (sample m k))
  rw [← mul_sub,norm_mul,norm_sub_rev (v (a k)),← e] at h
  have z := ha k
  rw [← e] at z
  change ‖c‖ ≤ m*ε
  have b := mul_le_mul_of_nonneg_left (spacing p ne) (norm_nonneg c)
  have r := mul_le_mul_of_nonneg_left (h.trans (add_le_add (ha j) z))
    (Nat.cast_nonneg (α := ℝ) m)
  linarith only [r,b]

theorem vanishes (c : ℂ) (v : S → ℂ)
    (cover : ∀ x : ℝ, ∃ s, c * phase x = v s) : c = 0 := by
  have h : ∀ x : ℝ, ∃ s, ‖c * phase x - v s‖ ≤ 0 := by
    intro x
    obtain ⟨i,e⟩ := cover x
    exact ⟨i,by rw [e,sub_self,norm_zero]⟩
  simpa using finite_orbit c v h

end ClockFlow.Static
