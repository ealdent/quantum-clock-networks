import Formal.ClockLampReturnAdaptive

/-!
Given m equally likely dates in an arithmetic progression,
ask adaptive yes/no questions on fresh copies and try to
name the date. A near period bounds the average accuracy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampReturn
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Stationary Storage Density LampLimit
open scoped ComplexConjugate
variable {a t s : ℝ}
open Selection Reservoir
variable {ε τ : ℝ} {I : Type} [Fintype I]

variable {m : ℕ} [NeZero m]

def accuracy (D : Plan a (Fin m)) (t τ : ℝ) :=
  (∑ i : Fin m, D.chance (t+(i.val:ℝ)*τ) i) / m

theorem estimate (D : Plan a (Fin m)) (t : ℝ) (e : 0 < ε) (q : Near a ε τ) :
    accuracy D t τ ≤ 1/(m:ℝ) + D.depth*(m*ε) := by
  let r := (D.depth:ℝ)*(m*ε)
  have b (i : Fin m) : D.chance (t+(i.val:ℝ)*τ) i ≤ D.chance t i + r := by
    have w := (abs_le.mp (D.adaptive e q i t i.val)).2
    have h : D.depth*((i.val:ℝ)*ε) ≤ r :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by exact_mod_cast i.isLt.le) e.le) (by positivity)
    linarith
  have h : (∑ i : Fin m, D.chance (t+(i.val:ℝ)*τ) i) ≤ 1 + (m:ℝ)*r := by
    apply (sum_le_sum (fun i _ => b i)).trans
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact add_le_add (D.total t) le_rfl
  have w : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  unfold accuracy
  apply (div_le_div_of_nonneg_right h w.le).trans_eq
  rw [add_div,mul_div_cancel_left₀ _ w.ne']

theorem random (a : ℝ) (m : ℕ) [NeZero m] :
    ∃ D : Plan a (Fin m), D.depth = 0 ∧ ∀ x y, accuracy D x y = 1/(m:ℝ) := by
  have h : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have b : ∑ _ : Fin m, 1/(m:ℝ) = 1 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ h.ne']
  refine ⟨.report (fun _ => 1/(m:ℝ)) (fun _ => by positivity) b.le,rfl,fun x y => ?_⟩
  simp only [accuracy,Plan.chance,b]

end ClockNetwork.LampReturn
