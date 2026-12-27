import Formal.ClockTwinTrace

/-!
The shared excitation yields a positive signal with exactly zero
energy width. Quantify the minimum squared error for an alternative
separable source which matches this signal.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
open Readout

variable (b : Bool) (e : (n:ZMod q) ≠ 0)
include e

omit [NeZero q] in
theorem dial_at (t : ZMod n) (c : ZMod q) (a : Shape n) :
    dial b (coordinate ((t,c),a)) = phase b t := by
  change phase b (Wall.index (Wall.texture t c)).1 = _
  rw [Wall.index_at e]

theorem alignment (u : Point n q → ℂ) (v : Point n q → ℂ) :
    ∑ x, conj (dial b x) * (conj (pack u x)*pack v x) =
      ∑ t : ZMod n, conj (phase b t) * reduced t (pack u) (pack v) := by
  rw [sum_legal e]
  · rw [Fintype.sum_prod_type]
    simp only [reading _ e,mul_sum,locate_value e,dial_at b e]
  intro z k
  simp [outside e _ k]

theorem exact_fringe : fringe b e (joint b n q) = amplitude n := by
  change ∑ x, response (modes b e) (share (modes b e).g (modes b e).h x) (dial b x) = _
  rw [sum_congr rfl (fun x _ => shared_response (modes b e) x (dial b x)),
    ← Complex.re_sum]
  dsimp only [modes,rest,travel]
  rw [alignment b e]
  change (∑ t, conj (phase b t) * reduced t (rest n q) (travel b n q)).re = _
  have k (t : ZMod n) : conj (phase b t) * reduced t (rest n q) (travel b n q) =
      (amplitude n:ℂ) / n := by
    rw [overlap_at b t e,← mul_div_assoc]
    linear_combination ((amplitude n:ℂ) / n)*phase_norm b t
  simp only [k,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n : (n:ℂ) ≠ 0),Complex.ofReal_re]

theorem coherent_test : mass (joint b n q) = 1 ∧
    widthSq (2+spacing n) (joint b n q) = 0 ∧
    0 < fringe b e (joint b n q) ∧ fringe b e (joint b n q)^2 = visibility n := by
  rw [exact_fringe b e]
  refine ⟨twin_unit b e,zero_width _ _ ?_,amplitude_pos,amplitude_sq⟩
  rw [Complex.ofReal_add,Complex.ofReal_ofNat,twin_stationary b e]

theorem matching_cost {I : Type} [Fintype I] (w : I → Twin (Basis n q)) (E : ℝ)
    (s : Separable w) (p : ∑ i, mass (w i) = 1)
    (a : ∑ i, fringe b e (w i) = fringe b e (joint b n q)) :
    spacing n ^ 2 * visibility n / 4 ≤ ∑ i, widthSq E (w i) := by
  have k := separable_width b e E w s p
  rw [a,exact_fringe b e,mul_pow,amplitude_sq] at k
  linarith

end ClockNetwork.Resonance
