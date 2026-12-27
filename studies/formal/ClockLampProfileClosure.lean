import Formal.ClockLampProfileInterior

/-!
Every boundary profile is a limit of exactly realized interior
profiles. The converse uses continuity of the finite variation
and the zero-sum identity. No endpoint attainment is assumed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampProfile
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampCut FiniteDial Spectrum Storage
variable {I J A Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype Y]
variable {a d z ε : ℝ} {n : ℕ}
open Stationary LampFrame
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)
variable (R : Rule levels a A)

theorem scaled (x : I → ℝ) {r : ℝ} (h : 0 ≤ r) :
    amount (r • x) = r * amount x := by
  simp only [amount,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg h,
    ← mul_sum,mul_div_assoc]

theorem closed (u : ℝ) (n : ℕ) : IsClosed {v : Fin (n+1) → ℝ | Allowed u v} := by
  have f : Continuous (fun v : Fin (n+1) → ℝ => ∑ i, v i) :=
    continuous_finset_sum _ (fun i _ => continuous_apply i)
  have g : Continuous (amount (I:=Fin (n+1))) :=
    (continuous_finset_sum _ (fun i _ => (continuous_apply i).abs)).div_const _
  exact (isClosed_eq f (continuous_const (y:=0))).inter (isClosed_le g continuous_const)

variable (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K) (p : Sharp P)
variable {u q : ℝ}
include f s c p
theorem region (H : IsLUB (unrestricted B W a) (1/2+u)) (h : a ≠ 0) (z : ℝ) (m : 0 ≤ d)
    (t : 0 < u) (e : q < u) (n : ℕ) :
    closure {v : Fin (n+1) → ℝ | Has B W a z d q v} = {v | Allowed u v} := by
  refine Set.Subset.antisymm (closure_minimal ?_ (closed u n)) ?_
  · rintro v ⟨A,i,R,g,_,_,_,rfl,_⟩
    exact necessary B W R f s c p H.1 g
  rintro v ⟨j,l⟩
  let g := fun r : ℝ => r • v
  have k : Continuous g := continuous_id.smul continuous_const
  have y : Set.Ioo (0:ℝ) 1 ⊆ g ⁻¹' closure {v : Fin (n+1) → ℝ | Has B W a z d q v} := by
    intro r w
    apply subset_closure
    apply interior B W f s c p H h z m _ _ e
    · simp only [g,Pi.smul_apply,smul_eq_mul,← mul_sum,j,mul_zero]
    rw [scaled _ w.1.le]
    exact (mul_le_mul_of_nonneg_left l w.1.le).trans_lt (mul_lt_of_lt_one_left t w.2)
  have a' := closure_minimal y (isClosed_closure.preimage k)
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at a'
  have w : g 1 ∈ closure {v : Fin (n+1) → ℝ | Has B W a z d q v} :=
    a' ⟨zero_le_one,le_rfl⟩
  simpa only [g,one_smul] using w

end ClockNetwork.LampProfile
