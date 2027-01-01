import SliceNeutralPointCompress

/-! # The linear operation of forming a marked shear in the neutral sector -/
noncomputable section
namespace ADM.Slice.NeutralPoint
open Quantum Filter Set MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusSpace (R Point eval axis avg avg_apply avg_translate translate eval_translate)
open TorusAtlas (Atlas Ball weaken cutoff includeFinite project)
open TorusAtlas.Clip (Window Labels domain data data_mem time time_mem compact compactSet
  mem_compactSet compact_subset uniform_sections)
open LatticeChart (shifted shifted_scale shifted_add shifted_delta)
open AntiWick (Invariant turn)
open AntiWick.Infinite (neutral physical operator Space End)
open AntiWick.Infinite.Packet (circle orbit orbit_bound orbit_continuous orbit_invariant husimi husimi_orbit)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1400000
variable {s c a : ℝ} {u : Atlas s c}
open AntiWick.Infinite (AllMode law analyze operator_inner weak_integrable physical_apply)

theorem combine {f : I → I → Labels → ℝ} {C : I → I → ℝ}
    (hf : ∀ i k, Measurable (f i k)) (hb : ∀ i k z, |f i k z| ≤ C i k)
    {g : Labels → ℝ} {D : ℝ} (hg : Measurable g) (hD : ∀ z, |g z| ≤ D)
    (r : I → I → ℝ) (he : ∀ z, ∑ i, ∑ k, r i k * f i k z = g z) :
    (∑ i, ∑ k, (r i k : ℂ) • operator (f i k) (hf i k) (hb i k)) = operator g hg hD := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  let b (i k : I) (z : Labels) :=
    (r i k : ℂ) * (conj (analyze AllMode x z) * (f i k z : ℂ) * analyze AllMode y z)
  have hi (i k : I) : Integrable (b i k) (law AllMode) :=
    (weak_integrable (f i k) (hf i k) (hb i k) x y).const_mul _
  have hj (i : I) : Integrable (fun z => ∑ k, b i k z) (law AllMode) :=
    integrable_finset_sum _ fun k _ => hi i k
  have eq (z : Labels) : conj (analyze AllMode x z) * (g z : ℂ) * analyze AllMode y z =
      ∑ i, ∑ k, b i k z := by
    rw [← he z]
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    unfold b
    ring
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    inner_sum,inner_smul_right,operator_inner,eq]
  rw [integral_finset_sum _ (fun i _ => hj i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun k _ => hi i k)]
  exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ)

/-- The same linear combination of nine *compressed* point components at every point. -/
theorem shear_eq (x : Point) (j : Fin 5) :
    (∑ i, ∑ k, (weight s a t j i k : ℂ) • pointOperator β ρ w h t x i k) =
      Motion.Readout.meter a ρ j h := by
  simp only [point_eq_average]
  rw [SymbolMetric.meter_eq β ρ w j h t]
  have hl := combine (f:=mean β ρ w h t) (C:=fun i k => (mean_bounded β ρ w h t i k).choose)
    (fun i k => (mean_cont β ρ w h t i k).measurable)
    (fun i k => (mean_bounded β ρ w h t i k).choose_spec)
    (SymbolMetric.symbol_continuous β ρ w j h t).measurable (SymbolMetric.symbol_bound β ρ w j h t)
    (weight s a t j) (weighted_mean β ρ w h t j)
  apply ContinuousLinearMap.ext
  intro y
  apply Subtype.ext
  have hq := DFunLike.congr_fun hl y.val
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply] at hq
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,Submodule.coe_sum,
    Submodule.coe_smul_of_tower,averaged,physical_apply]
  exact hq

#print axioms combine
#print axioms shear_eq
end ADM.Slice.NeutralPoint
