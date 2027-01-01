import DeSitterWickEnergy

/-! # Norm convergence on every finite occupation vector

For fixed net orientation and creation choices, distinct triads lead
to orthogonal output states among the nonvanishing transitions. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)

variable (e : Catalog) (B : Coeffs e) (w : Pattern) (q : Bool) (j : Signs)

def scalar (g : Ordered e) : ℂ :=
  oriented q (B g j) * (ladder e g.val q j w:ℂ)

theorem scalar_square (h : Decay e B) :
    Summable (fun g => ‖scalar e B w q j g‖^2) := by
  have he := energy_nonneg e w
  obtain ⟨C,hc⟩ := h (3 * energy e w) (by positivity)
  apply Burst.summable e _ (|C| * (1 + energy e w)^3)
  intro g
  have hk := Burst.sumK_pos g.val
  rw [scalar,norm_mul,oriented_norm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (ladder_nonneg _ _ _ _ _)]
  by_cases h₀ : ladder e g.val q j w = 0
  · rw [h₀,mul_zero]; positivity
  rw [mul_div_right_comm]
  exact mul_le_mul ((hc _ _ (loss_bound e w g.val q j h₀)).trans
    (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)))
    (ladder_le e w g.val q j) (ladder_nonneg _ _ _ _ _) (by positivity)

theorem entry_sum (h : Decay e B) :
    Summable (fun g : Ordered e => entry e g.val q j w (B g j)) := by
  let S := {g : Ordered e | ladder e g.val q j w ≠ 0}
  refine (summable_subtype_and_compl (s := S)).mp ?_
  constructor
  · let T : S → Pattern := fun g => target e g.val.val q j w
    have ht := Occupation.orthonormal.comp T (target_injective e q j w)
    have hs := (ht.orthogonalFamily.summable_iff_norm_sq_summable
      (fun g => scalar e B w q j g.val)).mpr ((scalar_square e B w q j h).subtype S)
    simpa only [LinearIsometry.toSpanSingleton_apply,Function.comp_apply,T,scalar,
      entry,rung,smul_smul] using hs
  · refine summable_zero.congr fun g => ?_
    have hg : ladder e g.val.val q j w = 0 := by
      exact not_not.mp (show ¬ladder e g.val.val q j w ≠ 0 from g.property)
    simp [entry,rung,hg]

def row : Space := ∑' g : Ordered e, monomial e g.val w (B g)

theorem row_sum (h : Decay e B) :
    HasSum (fun g : Ordered e => monomial e g.val w (B g)) (row e B w) := by
  apply Summable.hasSum
  unfold monomial
  exact summable_sum fun j _ => summable_sum fun q _ => entry_sum e B w q j h

def finiteRow (s : Finset Site) : Space :=
  ∑ g ∈ cutoff e s, monomial e g.val w (B g)

theorem finiteRow_limit (h : Decay e B) :
    Tendsto (finiteRow e B w) atTop (𝓝 (row e B w)) :=
  (row_sum e B w h).comp (cutoff_tendsto e)

theorem finiteRow_fixed (hw : momentum e w = 0) (s : Finset Site) :
    finiteRow e B w s ∈ fixed e :=
  (fixed e).sum_mem fun g _ => monomial_fixed e g.val w hw _

theorem row_fixed (h : Decay e B) (hw : momentum e w = 0) : row e B w ∈ fixed e :=
  (closed e).mem_of_tendsto (finiteRow_limit e B w h)
    (Eventually.of_forall (finiteRow_fixed e B w hw))

theorem finiteRow_symmetric (h : Hermitian e B) (s : Finset Site) (z : Pattern) :
    ⟪finiteRow e B w s,vector z⟫_ℂ = ⟪vector w,finiteRow e B z s⟫_ℂ := by
  rw [finiteRow,finiteRow,sum_inner,inner_sum]
  exact Finset.sum_congr rfl fun g _ => monomial_symmetric e g.val w z _ (h g)

theorem row_symmetric (h : Decay e B) (hh : Hermitian e B) (z : Pattern) :
    ⟪row e B w,vector z⟫_ℂ = ⟪vector w,row e B z⟫_ℂ := by
  have t : Tendsto (fun s => ⟪finiteRow e B w s,vector z⟫_ℂ) atTop (𝓝 ⟪row e B w,vector z⟫_ℂ) :=
    (finiteRow_limit e B w h).inner tendsto_const_nhds
  apply tendsto_nhds_unique t
  simp only [finiteRow_symmetric e B w hh]
  exact tendsto_const_nhds.inner (finiteRow_limit e B z h)

#print axioms entry_sum
#print axioms finiteRow_limit
#print axioms row_fixed
#print axioms row_symmetric
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
