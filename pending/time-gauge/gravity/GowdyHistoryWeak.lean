import GowdyHistoryGenerator
import Mathlib.Analysis.Calculus.MeanValue

/-! # Weak Schrödinger evolution tested against a moving strong state -/
noncomputable section
namespace ADM.Gowdy.History.Dynamics
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate
open Set
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Only the evolving test vector needs a strong derivative. -/
theorem variation {x y : ℝ → E} {v : E} {b : ℝ}
    (hx : HasDerivAt x v b) (hy : ContinuousAt y b) :
    HasDerivAt (fun t => ⟪x t - x b,y t⟫_ℂ) ⟪v,y b⟫_ℂ b := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((hasDerivAt_iff_tendsto_slope.mp hx).inner (𝕜 := ℂ)
    (hy.tendsto.mono_left nhdsWithin_le_nhds)).congr fun t => ?_
  simp only [slope_def_module,sub_self,inner_zero_left,sub_zero,
    ← Complex.coe_smul (t-b)⁻¹,inner_smul_left,Complex.conj_ofReal,smul_eq_mul]

theorem variation_iff {x y : ℝ → E} {H : E} {b : ℝ}
    (hx : HasDerivAt x ((-Complex.I) • H) b) (hy : ContinuousAt y b) :
    HasDerivAt (fun t => ⟪x b,y t⟫_ℂ) (-Complex.I * ⟪H,y b⟫_ℂ) b ↔
      HasDerivAt (fun t => ⟪x t,y t⟫_ℂ) 0 b := by
  have h := variation hx hy
  rw [inner_smul_left,map_neg,Complex.conj_I,neg_neg] at h
  constructor
  · intro he
    have hd := h.fun_add he
    simpa only [inner_sub_left,sub_add_cancel,neg_mul,add_neg_cancel] using hd
  · intro he
    have hd := he.fun_sub h
    simpa only [inner_sub_left,sub_sub_cancel,zero_sub,neg_mul] using hd

def Weak (H : ℝ → LinearPMap ℂ E E) (y : ℝ → E) : Prop :=
  Continuous y ∧ ∀ b, ∀ z : (H b).domain,
    HasDerivAt (fun t => ⟪z.val,y t⟫_ℂ) (-Complex.I * ⟪H b z,y b⟫_ℂ) b

theorem Weak.constant {H : ℝ → LinearPMap ℂ E E} {x y : ℝ → E}
    (hy : Weak H y) (hx : ∀ b, ∃ h : x b ∈ (H b).domain,
      HasDerivAt x ((-Complex.I) • H b ⟨x b,h⟩) b) (a b : ℝ) :
    ⟪x b,y b⟫_ℂ = ⟪x a,y a⟫_ℂ := by
  have hd (t : ℝ) : HasDerivAt (fun u => ⟪x u,y u⟫_ℂ) 0 t := by
    obtain ⟨h,hh⟩ := hx t
    exact (variation_iff hh hy.1.continuousAt).mp (hy.2 t ⟨x t,h⟩)
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) b a

#print axioms variation
#print axioms variation_iff
#print axioms Weak
#print axioms Weak.constant

end ADM.Gowdy.History.Dynamics
