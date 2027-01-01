import DeSitterBurstBase

/-! # A two-momentum summability criterion for the switched cubic source -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Burst

variable (e : Catalog)

/-- The third momentum is the sum of the first two. Its polarization is
the remaining independent finite choice. -/
def key (g : Ordered e) : (Site × Site) × Fin 2 := ((g.val.a,g.val.b),g.val.d.2)

theorem key_injective : Function.Injective (key e) := by
  intro g h he
  have ha : g.val.a = h.val.a := congrArg (fun z => z.1.1) he
  have hb : g.val.b = h.val.b := congrArg (fun z => z.1.2) he
  have hd : g.val.d.2 = h.val.d.2 := congrArg (fun z : (Site × Site) × Fin 2 => z.2) he
  apply ordered_ext e ha hb
  refine Prod.ext (Subtype.ext ?_) hd
  rw [← g.val.sum,← h.val.sum,ha,hb]

theorem site_fourth : Summable (fun s => 1 / siteK s ^ 4) := by
  have hi : Function.Injective (fun s : Site => indices (idx s 0)) := by
    intro a b h
    have hh := indices.injective h
    exact Prod.ext (congrArg (fun z : TensorForm.Index => z.1) hh) (congrArg (fun x => x.2.1) hh)
  have h := fourth_sum.comp_injective hi
  simpa only [Function.comp_def,indices_freq,siteK] using h

def majorant (z : (Site × Site) × Fin 2) :=
  1 / siteK z.1.1 ^ 4 * (1 / siteK z.1.2 ^ 4)

theorem majorant_sum : Summable majorant := by
  have hp : 0 ≤ (fun s => 1 / siteK s ^ 4) := fun _ => by positivity
  have h := site_fourth.mul_of_nonneg site_fourth hp hp
  simpa only [mul_one,majorant] using h.mul_of_nonneg
    (hasSum_fintype (fun _ : Fin 2 => (1:ℝ))).summable
    (fun x => mul_nonneg (hp _) (hp _)) (fun _ => zero_le_one)

theorem eighth_sum : Summable (fun g : Ordered e => 1 / sumK g.val ^ 8) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (majorant_sum.comp_injective (key_injective e))
  intro g
  change 1 / sumK g.val ^ 8 ≤ 1 / siteK g.val.a ^ 4 * (1 / siteK g.val.b ^ 4)
  rw [one_div_mul_one_div]
  have ha := siteK_pos g.val.a
  have hb := siteK_pos g.val.b
  have hd := siteK_pos g.val.d
  have h₁ : siteK g.val.a ≤ sumK g.val := by unfold sumK; linarith
  have h₂ : siteK g.val.b ≤ sumK g.val := by unfold sumK; linarith
  apply one_div_le_one_div_of_le (by positivity)
  rw [show sumK g.val ^ 8 = sumK g.val ^ 4 * sumK g.val ^ 4 by ring]
  exact mul_le_mul (pow_le_pow_left₀ ha.le h₁ _) (pow_le_pow_left₀ hb.le h₂ _)
    (by positivity) (by positivity)

/-- A uniform inverse fourth power of the sum of the three frequencies
suffices on the full lattice, with no angular or radial restriction. -/
theorem summable (B : Ordered e → ℂ) (C : ℝ)
    (h : ∀ g, ‖B g‖ ≤ C / (sumK g.val)^4) : Summable (fun g => ‖B g‖^2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ ((eighth_sum e).mul_left (C^2))
  intro g
  refine (pow_le_pow_left₀ (norm_nonneg _) (h g) 2).trans_eq ?_
  rw [div_pow,← pow_mul,show 4*2 = 8 from rfl,mul_one_div]

#print axioms key_injective
#print axioms site_fourth
#print axioms eighth_sum
#print axioms summable

end Burst

end ADM.Quantum.HJ.Flow.DeSitter.Torus
