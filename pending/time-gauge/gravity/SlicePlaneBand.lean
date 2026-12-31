import SlicePlaneSample

/-! # Normalized finite-thickness smearing in the normal coordinate -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Plane
open Pair Quantum MeasureTheory
open scoped InnerProduct Real
open TorusSpace (Point axis)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open AntiWick (turn)
open AntiWick.Infinite (neutral Space End component operator operator_inner operator_norm
  operator_selfAdjoint AllMode analyze law weak_integrable)
open AntiWick.Infinite.Packet (circle circle_continuous circle_bound turn_continuous)
variable {s c a h t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1800000
open NeutralPoint (value value_bounded value_cont mean mean_cont mean_bounded metric_turn
  pointFull pathFull evolvedFull)
open AntiWick.Infinite.Packet (turn_commute)
open TorusSpace (eval eval_translate)
variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ)

/-- A slab is an arbitrary normalized real weight in the normal coordinate,
with weak plane integration on every level. The support gap is in the
marked torus. -/
structure Slab (f : ℝ → ℝ) (center radius : ℝ) : Prop where
  pos : 0 < radius
  small : radius < π / 2
  nonneg : ∀ x, 0 ≤ f x
  integrable : Integrable f
  total : (∫ x, f x) = 1
  loc : ∀ x, f x ≠ 0 → |x-center| ≤ radius

def band (center d x : ℝ) :=
  (Ioc (center - d) (center + d)).indicator (fun _ => (2*d)⁻¹) x

theorem band_ok {d : ℝ} (hd : 0 < d) (hu : d < π/2) (b : ℝ) :
    Slab (band b d) b d := by
  refine ⟨hd,hu,fun x => ?_,?_,?_,?_⟩
  · exact indicator_nonneg (fun _ _ => by positivity) _
  · exact (integrableOn_const (s:=Ioc (b-d) (b+d)) (measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  · unfold band
    rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const,show b+d-(b-d)=2*d by ring,smul_eq_mul,
      mul_inv_cancel₀ (by positivity)]
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_of_indicator_ne_zero hx
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem gap {f g : ℝ → ℝ} {b d e x y : ℝ}
    (hf : Slab f b d) (hg : Slab g (b+π) e)
    (hx : f x ≠ 0) (hy : g y ≠ 0) : π-d-e ≤ y-x ∧ y-x ≤ π+d+e := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hf.loc x hx)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hg.loc y hy)
  constructor <;> linarith

/-- The nested weak integrals of the original point fields. -/
def fromSites (x : ℝ) (u v : Space) : ℂ :=
  (2*π)⁻¹ • ∫ y in Ioc 0 (2*π), (2*π)⁻¹ • ∫ z in Ioc 0 (2*π),
    ⟪u,evolvedFull β ρ w h t (x • axis 0 + y • axis 1 + z • axis 2) 0 1 v⟫_ℂ

theorem plane_integral (x : ℝ) (u v : Space) :
    fromSites β ρ w h t x u v = ⟪u,strip β ρ w h t v⟫_ℂ := by
  unfold fromSites
  rw [(strip_mean β ρ w h t (x • axis 0) u v).2]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  exact (wire_mean β ρ w h t _ u v).2.symm

/-- Three-dimensional weak smearing of the original family. -/
def Reads (f : ℝ → ℝ) (Y : Op Space) : Prop :=
  ∀ u v : Space, ⟪u,Y v⟫_ℂ = ∫ x, f x • fromSites β ρ w h t x u v

theorem reads_strip {f : ℝ → ℝ} {b d : ℝ} (hf : Slab f b d) :
    Reads β ρ w h t f (strip β ρ w h t) := by
  intro u v
  simp only [plane_integral,integral_smul_const,hf.total,one_smul]
#print axioms band_ok
#print axioms gap
#print axioms plane_integral
#print axioms reads_strip

end Plane

end ADM.Slice
