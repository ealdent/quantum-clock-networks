import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! # Uniform log-time clock bound

The full real line is covered because the speed is bounded below on
all real log times. Inverting converts this into a global stability bound. -/

noncomputable section
namespace ADM.Gowdy.Cross.Volume
open Real Filter Set
open scoped Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

variable {f : ℝ → ℝ} {s t : ℝ}

def Clock (f : ℝ → ℝ) : Prop := ∀ τ, 3/4 ≤ deriv f τ

theorem Clock.deriv_pos (h : Clock f) (τ : ℝ) : 0 < deriv f τ :=
  lt_of_lt_of_le (by norm_num) (h τ)

theorem Clock.differentiable (h : Clock f) : Differentiable ℝ f :=
  fun x => differentiableAt_of_deriv_ne_zero (h.deriv_pos x).ne'

theorem Clock.growth (h : Clock f) (hst : s ≤ t) :
    3/4 * (t-s) ≤ f t - f s :=
  mul_sub_le_image_sub_of_le_deriv h.differentiable h hst

theorem Clock.strict (h : Clock f) : StrictMono f :=
  strictMono_of_deriv_pos h.deriv_pos

theorem Clock.onto (h : Clock f) : Function.Surjective f := by
  intro y
  let a := (4/3) * (y - f 0)
  rcases le_total 0 a with ha | ha
  · have hg := h.growth ha
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc ha h.differentiable.continuous.continuousOn
      (show y ∈ Icc (f 0) (f a) from by constructor <;> dsimp [a] at * <;> linarith)
    exact ⟨x,hx⟩
  have hg := h.growth ha
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc ha h.differentiable.continuous.continuousOn
    (show y ∈ Icc (f a) (f 0) from by constructor <;> dsimp [a] at * <;> linarith)
  exact ⟨x,hx⟩

theorem Clock.stability (h : Clock f) (s t : ℝ) : |s-t| ≤ 4/3 * |f s-f t| := by
  rcases le_total s t with he | he
  · rw [abs_of_nonpos (sub_nonpos.mpr he),abs_of_nonpos (sub_nonpos.mpr (h.strict.monotone he))]
    linarith [h.growth he]
  rw [abs_of_nonneg (sub_nonneg.mpr he),abs_of_nonneg (sub_nonneg.mpr (h.strict.monotone he))]
  linarith [h.growth he]

theorem Clock.read (h : Clock f) (y : ℝ) : f (Function.invFun f y) = y :=
  Function.invFun_eq (h.onto y)

theorem Clock.recover (h : Clock f) (t : ℝ) : Function.invFun f (f t) = t :=
  Function.leftInverse_invFun h.strict.injective t

theorem Clock.lipschitz (h : Clock f) : LipschitzWith (4/3) (Function.invFun f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he := h.stability (Function.invFun f x) (Function.invFun f y)
  rw [h.read,h.read] at he
  simpa only [Real.dist_eq,NNReal.coe_div,NNReal.coe_ofNat] using he

theorem Clock.inverse_rate (h : Clock f) (y : ℝ) :
    HasDerivAt (Function.invFun f) (deriv f (Function.invFun f y))⁻¹ y :=
  HasDerivAt.of_local_left_inverse h.lipschitz.continuous.continuousAt
    (h.differentiable _).hasDerivAt (h.deriv_pos _).ne' (Eventually.of_forall h.read)

#print axioms Clock
#print axioms Clock.deriv_pos
#print axioms Clock.differentiable
#print axioms Clock.growth
#print axioms Clock.strict
#print axioms Clock.onto
#print axioms Clock.stability
#print axioms Clock.read
#print axioms Clock.recover
#print axioms Clock.lipschitz
#print axioms Clock.inverse_rate

end ADM.Gowdy.Cross.Volume
