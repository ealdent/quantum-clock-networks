import GowdyBackWeyl

/-! # Gauge invariance of the spatial mean change of the reconstructed field

The commutator with the infinitesimal translation is a derivation.
Both velocity and gradient rotate as real pairs. Their ordered squares
have zero summed commutator by the skewness of the spatial derivative.
-/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000
variable {ι A : Type*} [Fintype ι] [Ring A] [Algebra ℝ A]

namespace Frame
variable {B : Frame ι} {q p : ι → A} {R : A}

omit [Fintype ι] in
theorem Rotates.evolve (hq : B.Rotates R q) (hp : B.Rotates R p) (u v : ℕ → ℝ) :
    B.Rotates R (B.evolve q p u v) := by
  intro i
  simp only [Frame.evolve,map_add,map_smul,hq i,hp i,rotate,B.same]
  module

omit [Fintype ι] in
theorem Rotates.rotate (hq : B.Rotates R q) : B.Rotates R (B.rotate q) := by
  intro i
  rw [Frame.rotate,map_smul,hq]
  rfl

theorem Rotates.sum_sq (hq : B.Rotates R q) :
    ad R (∑ i, q i * q i) = 0 := by
  simp only [map_sum,ad_mul,hq _,Finset.sum_add_distrib,B.by_parts,neg_add_cancel]

theorem energy_commutes (hq : B.Rotates R q) (hp : B.Rotates R p) (t : ℝ) :
    ad R (B.energyAt q p t) = 0 := by
  have h₁ : B.Rotates R (B.velocity q p t) := hq.evolve hp _ _
  have h₂ : B.Rotates R (B.position q p t) := hq.evolve hp _ _
  rw [energyAt,map_smul,map_add,h₁.sum_sq,h₂.rotate.sum_sq,add_zero,smul_zero]

theorem mean_commutes (hq : B.Rotates R q) (hp : B.Rotates R p) {t : ℝ} (ht : 0 < t) :
    ad R ((B.packet q p).meanChange t) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro L
  change (L.comp (ad R)) ((B.packet q p).meanChange t) = 0
  rw [B.mean_energy q p _ ht]
  simp only [LinearMap.comp_apply,energy_commutes hq hp,map_zero,
    intervalIntegral.integral_zero,mul_zero]

/-- This is the generator of spatial differentiation, in the sign
convention where the real derivation is i times the momentum operator. -/
theorem translates (hq : B.Rotates R q) (hp : B.Rotates R p) (t x : ℝ) :
    ad R ((B.packet q p).phi (t,x)) = (B.packet q p).grad (t,x) := by
  have h : B.Rotates R (B.position q p t) := hq.evolve hp _ _
  rw [packet_phi,packet_grad]
  simp only [series,map_sum,map_smul,h _]

theorem mean_preserves {V : Type*} [AddCommGroup V] [Module ℂ V]
    {R : Module.End ℂ V} {q p : ι → Module.End ℂ V}
    (hq : B.Rotates R q) (hp : B.Rotates R p) {t : ℝ} (ht : 0 < t)
    {ψ : V} (hψ : R ψ = 0) : R ((B.packet q p).meanChange t ψ) = 0 := by
  have e := (ad_zero _ _).mp (mean_commutes hq hp ht)
  rw [← Module.End.mul_apply,e,Module.End.mul_apply,hψ,map_zero]

#print axioms energy_commutes
#print axioms mean_commutes
#print axioms translates
#print axioms mean_preserves
end Frame
end ADM.Gowdy.Back
