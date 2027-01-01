import SliceNeutralPointAverage
import SliceNoiseBase

/-! # Equality of operators after compression to the translation-neutral space -/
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

open AntiWick.Infinite (diagonal physical_selfAdjoint)

theorem orbit_compress {f g : Labels → ℝ} {C D : ℝ}
    (hc : Continuous f) (hC : ∀ z, |f z| ≤ C)
    (hg : Measurable g) (hD : ∀ z, |g z| ≤ D)
    (hi : ∀ j : I, Invariant (AntiWick.Infinite.component j) g)
    (he : orbit f = g) :
    compress neutral.subtypeₗᵢ (operator f hc.measurable hC) = physical g hg hD hi := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro x
  change ⟪compress neutral.subtypeₗᵢ (operator f hc.measurable hC) x,x⟫_ℂ =
    ⟪physical g hg hD hi x,x⟫_ℂ
  rw [← inner_conj_symm,← inner_conj_symm (physical _ _ _ _ x) x]
  congr 1
  rw [compress_apply,ContinuousLinearMap.adjoint_inner_right]
  change ⟪x.val,operator f hc.measurable hC x.val⟫_ℂ = ⟪x.val,operator g hg hD x.val⟫_ℂ
  rw [AntiWick.Infinite.diagonal,AntiWick.Infinite.diagonal]
  have h := husimi_orbit x 1 hc hC
  rw [he] at h
  simp only [husimi,Real.sqrt_one,one_smul] at h
  rw [h]

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ)

/-- Anti-Wick operator of the local chart metric, before imposing the residual gauge. -/
def pointFull (x : Point) (i k : I) : Space →L[ℂ] Space :=
  operator _ (value_cont β ρ w h t x i k).measurable
    (value_bounded β ρ w h t x i k).choose_spec

/-- Orthogonal compression, which does not require the raw symbol to be invariant. -/
def pointOperator (x : Point) (i k : I) : End :=
  compress neutral.subtypeₗᵢ (pointFull β ρ w h t x i k)

/-- Independent quantization of the invariant spatial mean. -/
def averaged (i k : I) : End :=
  physical _ (mean_cont β ρ w h t i k).measurable (mean_bounded β ρ w h t i k).choose_spec
    (mean_invariant β ρ w h t i k)

theorem point_eq_average (x : Point) (i k : I) :
    pointOperator β ρ w h t x i k = averaged β ρ w h t i k :=
  orbit_compress (value_cont β ρ w h t x i k) _ _ _ _ (orbit_value β ρ w h t x i k)

theorem point_independent (x y : Point) (i k : I) :
    pointOperator β ρ w h t x i k = pointOperator β ρ w h t y i k := by
  rw [point_eq_average,point_eq_average]

theorem point_selfAdjoint (x : Point) (i k : I) :
    IsSelfAdjoint (pointOperator β ρ w h t x i k) := by
  rw [point_eq_average]
  exact physical_selfAdjoint _ _ _ _

#print axioms orbit_compress
#print axioms point_eq_average
#print axioms point_selfAdjoint
end ADM.Slice.NeutralPoint
