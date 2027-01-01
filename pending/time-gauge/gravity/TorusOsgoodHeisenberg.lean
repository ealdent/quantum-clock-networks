import TorusOsgoodDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Strong Heisenberg differentiation with a moving test -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 480000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {h t δ ε : ℝ}

/-- Scaled Heisenberg commutator for the convention iℏ v' = K v. -/
def bracket (h : ℝ) (K B : E →L[ℂ] E) : E →L[ℂ] E :=
  (Complex.I / (h:ℂ)) • (K * B - B * K)

def expect (B : E →L[ℂ] E) (x : E) := (⟪x,B x⟫_ℂ).re

theorem expect_le {B R : E →L[ℂ] E} {v : E} (hv : ‖v‖ ≤ 1) (h : ‖B-R‖ ≤ ε) :
    |expect B v - expect R v| ≤ ε := by
  rw [expect,expect,← Complex.sub_re,← inner_sub_right,← ContinuousLinearMap.sub_apply]
  have q := ((B-R).le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans h)
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hv).trans q))

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {v : ℝ → E} {B : ℝ → E →L[ℂ] E} {R K : E →L[ℂ] E}

/-- A strong derivative plus a local bound suffices for a varying vector. -/
theorem strong_apply {u : E}
    (hv : HasDerivAt v u t) (hB : ∀ y, HasDerivAt (fun s => B s y) (R y) t)
    (hb : ∀ᶠ s in 𝓝 t, ‖B s‖ ≤ C) :
    HasDerivAt (fun s => B s (v s)) (R (v t) + B t u) t := by
  have huv := hasDerivAt_iff_tendsto_slope.mp hv
  have hz : Tendsto (fun s => B s (_root_.slope v t s - u)) (𝓝[≠] t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hq : Tendsto (fun s => C * ‖_root_.slope v t s - u‖) (𝓝[≠] t) (𝓝 0) := by
      simpa using ((huv.sub_const u).norm.const_mul C)
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hq
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds] with s hs
    exact ((B s).le_opNorm _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  have hu := (hB u).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={t}ᶜ))
  have e := (hasDerivAt_iff_tendsto_slope.mp (hB (v t))).add (hz.add hu)
  rw [zero_add] at e
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine e.congr' (Eventually.of_forall (fun s => ?_))
  simp only [slope_def_module,map_sub,ContinuousLinearMap.map_smul_of_tower,smul_sub]
  abel

variable [CompleteSpace E]

theorem heisenberg
    (hk : IsSelfAdjoint K)
    (hv : HasDerivAt v ((-Complex.I / (h:ℂ)) • K (v t)) t)
    (hB : ∀ y, HasDerivAt (fun s => B s y) (R y) t)
    (hb : ∀ᶠ s in 𝓝 t, ‖B s‖ ≤ C) :
    HasDerivAt (fun s => expect (B s) (v s))
      (expect (R + bracket h K (B t)) (v t)) t := by
  have e := hv.inner ℂ (strong_apply hv hB hb)
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t e).congr_deriv
  unfold expect
  apply congrArg (fun s : ℂ => Complex.reCLM s)
  have hq : ⟪K (v t),B t (v t)⟫_ℂ = ⟪v t,K (B t (v t))⟫_ℂ :=
    hk.isSymmetric _ _
  simp only [bracket,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul,inner_add_right,
    inner_smul_right,inner_smul_left,inner_sub_right,hq,map_div₀,map_neg,Complex.conj_I,
    Complex.conj_ofReal,neg_neg]
  ring

#print axioms expect_le
#print axioms strong_apply
#print axioms heisenberg
end ADM.Quantum.Osgood
