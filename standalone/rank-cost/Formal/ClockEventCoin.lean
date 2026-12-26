import Formal.ClockEventLine

/-!
A bounded function of the sharp labels defines one
global binary test. The same effect can be used at
every setting and has exactly the chosen responses.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable (L : Model d X Y) (r : Y → ℂ)
variable (f : Choice d → ℝ)
def dialTest (X Y : Type) := controlled (fun q => (f q:ℂ) • (1:Operator Y)) X

omit [Fintype X] [Fintype Y] [NeZero d] in
theorem test_value (u : Space d X × Y → ℂ) (t : Space d X × Y) :
    dialTest f X Y u t = (f t.1.1:ℂ) * u t := rfl

theorem test_sharp : Sharp L (dialTest f X Y) :=
  sharp_control L _ (fun _ => (Commute.one_right _).smul_right _)

theorem test_effect (p : ∀ q, f q ∈ Set.Icc (0:ℝ) 1) : Effect (dialTest f X Y) := by
  apply control_effect
  intro q
  have g (v : Y → ℂ) : mean ((f q:ℂ) • (1:Operator Y)) v = f q * weight v := by
    rw [mean,LinearMap.smul_apply,Module.End.one_apply,Selection.dot_scale_r,
      dot_self,← Complex.ofReal_mul,Complex.ofReal_re]
  refine ⟨?_,fun v => by rw [g]; exact mul_nonneg (p q).1 (weight_nn _),
    fun v => by rw [g]; exact mul_le_of_le_one_left (weight_nn _) (p q).2⟩
  intro u v
  simp only [LinearMap.smul_apply,Module.End.one_apply,
    Selection.dot_scale_r,Selection.dot_scale_l,Complex.conj_ofReal]

theorem test_reads (h : weight r = 1) (q : Choice d) :
    outcome L (dialTest f X Y) r q = f q := by
  rw [outcome,mean,dialTest,control_on_state,dot_product,dot_self,sharp_weight,
    Complex.ofReal_one,one_mul,LinearMap.smul_apply,Module.End.one_apply,
    Selection.dot_scale_r,dot_self,h,Complex.ofReal_one,mul_one,Complex.ofReal_re]

def usable (T : Operator (Space d X × Y)) (ε : ℝ) :=
  Effect T ∧ Sharp L T ∧ Witness.BoundedBy (residual L T) (ε^2)

theorem range_of (T : Operator (Space d X × Y)) (e : Effect T) (h : weight r = 1)
    (p : Choice d) : outcome L T r p ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨e.lower _,(e.upper _).trans_eq ?_⟩
  rw [mass_product,sharp_weight,h,mul_one]

end ClockNetwork.Event
