import SliceNeutralPointLinear

/-! # A marked traceless shear from the actual spacetime block at one spatial point -/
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

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ)
  (x : Point) (j : Fin 5)

theorem value_ambient (b : TorusAtlas.Gauge u) (i k : I) (z : Labels) :
    value β ρ w h t x i k z =
      SymbolMetric.block (SymbolMetric.ambient β ρ w b h z) t x i k := by
  rw [SymbolMetric.ambient,SymbolMetric.block_eq]
  rfl

def marked (z : Labels) : ℝ :=
  ∑ i, ∑ k, weight s a t j i k * value β ρ w h t x i k z

theorem marked_formula (b : TorusAtlas.Gauge u) (z : Labels) :
    marked β ρ w h t x j z =
      (a⁻¹ / Real.exp (2*time s a (s+t))) *
        ∑ i, ∑ k, eval x (TorusModuli.basis j i k) *
          SymbolMetric.block (SymbolMetric.ambient β ρ w b h z) t x i k := by
  simp only [marked,weight,value_ambient β ρ w h t x b,TorusModuli.basis,TorusModuli.uniform,
    map_smul,map_one,smul_eq_mul,mul_one,mul_assoc,Finset.mul_sum]

theorem marked_cont : Continuous (marked β ρ w h t x j) :=
  continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun k _ =>
    continuous_const.mul (value_cont β ρ w h t x i k)

theorem marked_bound : ∃ C : ℝ, ∀ z, |marked β ρ w h t x j z| ≤ C := by
  refine ⟨∑ i, ∑ k, |weight s a t j i k| * (value_bounded β ρ w h t x i k).choose,fun z => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((value_bounded β ρ w h t x i k).choose_spec z)
    (abs_nonneg _)

/-- Full Fock operation, before orthogonal projection. -/
def markedFull : Space →L[ℂ] Space :=
  operator _ (marked_cont β ρ w h t x j).measurable (marked_bound β ρ w h t x j).choose_spec

theorem markedFull_eq :
    markedFull β ρ w h t x j =
      ∑ i, ∑ k, (weight s a t j i k : ℂ) • pointFull β ρ w h t x i k := by
  exact (combine (f:=value β ρ w h t x)
    (C:=fun i k => (value_bounded β ρ w h t x i k).choose)
    (fun i k => (value_cont β ρ w h t x i k).measurable)
    (fun i k => (value_bounded β ρ w h t x i k).choose_spec)
    (marked_cont β ρ w h t x j).measurable (marked_bound β ρ w h t x j).choose_spec
    (weight s a t j) (fun _ => rfl)).symm

theorem marked_compress :
    compress neutral.subtypeₗᵢ (markedFull β ρ w h t x j) = Motion.Readout.meter a ρ j h := by
  rw [markedFull_eq]
  simp only [map_sum,map_smul]
  exact shear_eq β ρ w h t x j

theorem symmetric (i k : I) :
    pointOperator β ρ w h t x i k = pointOperator β ρ w h t x k i := by
  have he : mean β ρ w h t i k = mean β ρ w h t k i := funext fun z =>
    congrArg avg ((g (u.z (Sharp.Free.Clock.point β ρ w t (Real.sqrt h • z)))).sq i k)
  rw [point_eq_average]
  exact (orbit_compress (value_cont β ρ w h t x k i)
    (value_bounded β ρ w h t x k i).choose_spec (mean_cont β ρ w h t i k).measurable
    (mean_bounded β ρ w h t i k).choose_spec (mean_invariant β ρ w h t i k)
    ((orbit_value β ρ w h t x k i).trans he.symm)).symm

#print axioms marked_formula
#print axioms marked_compress
#print axioms symmetric
end ADM.Slice.NeutralPoint
