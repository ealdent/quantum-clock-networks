import Formal.ClockSpectralDirectionChannels

/-!
A missing imaginary invariant gives arbitrarily accurate
common time reflections, at bounded gaps. One reflection
works simultaneously on the entire real line.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SpectralDirection
open Readout Resonance Register Offset Apparatus Grouped

open Density Storage
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] {ω : I → ℝ} {z c : I → ℂ} {ε : ℝ}
open Onset
variable {label : I → J} {p : J → ℝ → ℝ} {t h : ℝ} {f : Bool}

omit [Fintype I] in
theorem reversal (h : ∀ i, c i ≠ 0) (i : I) (v : ℝ) :
    ‖amplitudes ω c v false i - c i‖ =
      ‖c i‖ * ‖rotation (ω i) v - ratio c i‖ := by
  rw [← norm_mul, mul_sub, ratio,mul_div_cancel₀ _ (h i)]
  simpa [amplitudes] using
    Complex.norm_conj (c i * rotation (ω i) v - conj (c i))

theorem reflected (r : Expansion label ω c p) {v δ : ℝ} (d : 0 ≤ δ)
    (a : ∀ i, ‖rotation (ω i) v - ratio c i‖ ≤ δ) (j : J) (s : ℝ) :
    |p j (v-s) - p j s| ≤ (∑ i, ‖c i‖)*δ := by
  have e : p j (v-s) = offset p v false j s := rfl
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,e,series r,r.formula,
    Onset.signal,Onset.signal,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun i => ‖c i‖*δ) ?_).trans ?_)
  · intro i _
    rw [← sub_mul,norm_mul,mod_one,mul_one,reversal r.active]
    exact mul_le_mul_of_nonneg_left (a i) (norm_nonneg _)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _) d

theorem mirrors (r : Expansion label ω c p) (w : ¬ Witness ω c) (d : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ T : ℝ, ∃ v ∈ Set.Icc T (T+L), ∀ t f j s,
      |offset p (v-t) (!f) j s - offset p t f j s| ≤ ε := by
  let B := (∑ i, ‖c i‖)+1
  have m : 0 < B := add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => norm_nonneg _) one_pos
  have b := div_pos d m
  obtain ⟨L,l,a⟩ := approximate ((criterion r.active).mpr w) (unit r.active) b
  refine ⟨L,l,fun T => ?_⟩
  obtain ⟨v,g,q⟩ := a T
  refine ⟨v,g,fun t f j s => ?_⟩
  have i : offset p (v-t) (!f) j s = p j (v-(t + if f then s else -s)) := by
    cases f <;> simp [offset] <;> ring_nf
  rw [i,offset]
  apply (reflected r b.le (fun k => (q k).le) _ _).trans
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) b.le).trans_eq
    (mul_div_cancel₀ _ m.ne')

end ClockNetwork.SpectralDirection
