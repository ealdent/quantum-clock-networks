import SliceReductionResponse
import SliceSiteVelocity

/-! Instantaneous noncommutation on the reduced space from the finite-time response. -/
noncomputable section
namespace ADM.Slice.Reduction
open Filter Set Pair Quantum
open scoped Topology InnerProductSpace
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral Space)
open NeutralPoint (evolved evolvedFull evolvedFull_compress evolvedFull_deriv
  evolvedFull_selfAdjoint siteVelocity)

set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {G : ℝ → X → Op E} {c D r : ℝ}

/-- Pass the commutator lower bound to a single, fixed velocity at a fixed site.
There is no loss in the constant. -/
theorem Response.velocity (g : Response G c D) (hr : |r| < D) (y : X) {V : Op E}
    (ht : HasDerivAt (fun t => G t y) V r) :
    c ≤ ‖G r y * V - V * G r y‖ := by
  have hl := (hasDerivAt_iff_tendsto_slope.mp
    ((ht.const_mul (G r y)).fun_sub (ht.mul_const (G r y)))).norm
  apply ge_of_tendsto hl
  have hi : ∀ᶠ t : ℝ in 𝓝 r, |t| < D :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds hr)
  filter_upwards [self_mem_nhdsWithin,hi.filter_mono nhdsWithin_le_nhds] with t hn he
  change t ≠ r at hn
  rw [slope_def_module,sub_self,sub_zero,norm_smul,Real.norm_eq_abs,abs_inv,
    le_inv_mul_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn)),mul_comm |t-r|]
  exact g.lower r t hr.le he.le y y

variable {s c₀ a : ℝ} {u : Atlas s c₀}

theorem siteVelocity_selfAdjoint (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (h : ℝ) (ha : |r| < a) (y : X) (i k : I) :
    IsSelfAdjoint (siteVelocity β ρ w h r y i k) := by
  have hd := evolvedFull_deriv β ρ w h ha y i k
  have hs := (starL' ℝ (A:=Op Space)).hasFDerivAt.comp_hasDerivAt r hd
  change HasDerivAt (fun t => star (evolvedFull β ρ w h t y i k))
    (star (siteVelocity β ρ w h r y i k)) r at hs
  have he (t : ℝ) : star (evolvedFull β ρ w h t y i k) = evolvedFull β ρ w h t y i k :=
    evolvedFull_selfAdjoint β ρ w h t y i k
  simp only [he] at hs
  exact hs.unique hd

/-- Compression differentiates the unrestricted field entry-wise in operator norm. -/
theorem evolved_deriv (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (h : ℝ) (ha : |r| < a) (y : X) (i k : I) :
    HasDerivAt (fun t => evolved β ρ w h t y i k)
      (compress neutral.subtypeₗᵢ (siteVelocity β ρ w h r y i k)) r := by
  simpa only [evolvedFull_compress] using
    compress_deriv neutral.subtypeₗᵢ (evolvedFull_deriv β ρ w h ha y i k)

variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {h : ℝ}

/-- The product in this conclusion is a product of compressed operators,
so no multiplicativity of the compression is invoked. -/
theorem vacuum_velocity (g : Response (fun t x => evolved β ρ w h t x 0 1) c D)
    (hr : |r| < D) (ha : |r| < a) (y : X) :
    c ≤ ‖compress neutral.subtypeₗᵢ (evolvedFull β ρ w h r y 0 1) *
        compress neutral.subtypeₗᵢ (siteVelocity β ρ w h r y 0 1) -
      compress neutral.subtypeₗᵢ (siteVelocity β ρ w h r y 0 1) *
        compress neutral.subtypeₗᵢ (evolvedFull β ρ w h r y 0 1)‖ := by
  rw [evolvedFull_compress]
  exact g.velocity hr y (evolved_deriv β ρ w h ha y 0 1)

#print axioms Response.velocity
#print axioms siteVelocity_selfAdjoint
#print axioms evolved_deriv
#print axioms vacuum_velocity
end ADM.Slice.Reduction
