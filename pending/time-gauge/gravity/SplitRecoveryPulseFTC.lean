import SplitRecovery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # The adjoint graph equation for integrated weak Schrödinger orbits -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 850000
variable {β κ : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {B : Wave.Form β κ}
  {s : ℕ → ℝ} {z : ℕ → ℂ} {ψ : ℕ → ℝ → H} {C : ℝ}

/-- The sign convention is exp(−it(Aⱼ−zⱼ)). Only scalar tests are differentiated. -/
structure Pulse (J : Poly β κ → H) (A : ℕ → Op β κ)
    (z : ℕ → ℂ) (ψ : ℕ → ℝ → H) : Prop where
  continuous : ∀ j, Continuous (ψ j)
  test : ∀ j u t, HasDerivAt (fun r => ⟪J u,ψ j r⟫_ℂ)
    (-Complex.I * (⟪J (A j u),ψ j t⟫_ℂ - z j * ⟪J u,ψ j t⟫_ℂ)) t

variable [CompleteSpace H]

private theorem integral_right {g : ℝ → H} (hg : Continuous g) (u : H) (a b : ℝ) :
    (∫ r in a..b, ⟪u,g r⟫_ℂ) = ⟪u,(∫ r in a..b, g r)⟫_ℂ :=
  (innerSL ℂ u).intervalIntegral_comp_comm (hg.intervalIntegrable a b)

/-- Both endpoints may vary with the cutoff. -/
theorem Pulse.integrated (hp : Pulse J A z ψ) (a b : ℕ → ℝ) :
    Graph J A (fun j => ∫ r in a j..b j, ψ j r)
      (fun j => Complex.I • (ψ j (b j) - ψ j (a j)) + z j • (∫ r in a j..b j, ψ j r)) := by
  intro j u
  have hc (w : H) : Continuous (fun r => ⟪w,ψ j r⟫_ℂ) :=
    continuous_const.inner (hp.continuous j)
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a j) (b:=b j)
    (fun t _ => hp.test j u t)
    ((continuous_const.mul ((hc _).sub (continuous_const.mul (hc _)))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    ((hc _).intervalIntegrable _ _) ((continuous_const.mul (hc _)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_right (hp.continuous j),
    integral_right (hp.continuous j)] at hd
  rw [inner_add_right,inner_smul_right,inner_sub_right,inner_smul_right,←hd,←mul_assoc,
    mul_neg,Complex.I_mul_I,neg_neg,one_mul,sub_add_cancel]

theorem Pulse.integral_collapse (hp : Pulse J A z ψ) (hJ : Realizes J)
    (ha : Wave.Converges A B) (h : Moments (rescale s A) V)
    (hs : Tendsto s atTop atTop) (hc : ∀ j t, ‖ψ j t‖ ≤ C)
    (a b : ℕ → ℝ) {v : H}
    (hv : Tendsto (fun j => ∫ r in a j..b j, ψ j r) atTop (𝓝 v)) :
    v = 0 := by
  refine forced_zero hJ ha h hs hv (b:=fun j => Complex.I • (ψ j (b j) - ψ j (a j)))
    ⟨C+C,Eventually.of_forall fun j => ?_⟩ z (hp.integrated a b)
  rw [norm_smul,Complex.norm_I,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hc _ _) (hc _ _))

#print axioms Pulse
#print axioms Pulse.integrated
#print axioms Pulse.integral_collapse
end ADM.SplitWick.Recovery
