import ExpandingFourthExpansion
import ExpandingFourthMomentum
import RetardedTrace

/-! # The local curvature invariant in the fourth-order branch correction -/
noncomputable section
namespace ADM.Quantum.Response.Fourth
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "A₀" => Conformal.curvature
local notation "v₀" => region.calculus.value

theorem read_ricci (z : Q) (i j : I) :
    region.read z (ricci region.space metric.G i j) = ricci chart (g z).G i j := by
  simp only [ricci,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,dT,ADM.act,ADM.jac,trace,diag,slice,
    map_sum,Retarded.read_sub,map_add,map_mul,Region.read_space,read_G]

theorem read_invariant (z : Q) :
    region.read z (invariant metric) = invariant (g z) := by
  simp only [invariant,pair,both,Metric.ric,constR,Retarded.read_sub,map_pow,
    map_mul,map_sum,read_ricci,read_b,AlgHom.commutes]

theorem density_read (z : Q) :
    region.read z density = (g z).v * invariant (g z) := by
  apply detect_field
  intro N
  have e := density_value z N
  rw [← Half.gamma_freeze] at e
  change avg (region.read z (region.constant N * density)) = _ at e
  rwa [map_mul,Region.read_const] at e

/-- Equality as densities, before integration or quotienting by total derivatives. -/
theorem density_eq : density = metric.v * invariant metric := by
  apply region.extForm
  intro z
  rw [density_read,map_mul,read_v,read_invariant]

/-- The trace of the Euler derivative for an arbitrary conformal multiplier. -/
theorem conformal_variation (f : L) :
    ofLabel (Conformal.Z f (metric.v * invariant metric)) =
      -ofLabel (f * (metric.v * invariant metric)) := by
  rw [← density_eq,variation]

theorem ricciPair_exact (r : R) :
    ricciPair r = (-2:ℂ) • mult (Half.lapse r * (metric.v * invariant metric)) := by
  rw [pair_mult,density_eq]

theorem feedback_exact (a : ℝ) (r : R) :
    feedback a r = (a:ℂ)^2 • mult (Half.lapse r * (metric.v * invariant metric)) := by
  rw [feedback,ricciPair_exact,smul_smul]
  congr 1
  linear_combination -(a:ℂ)^2 * Complex.I_sq

theorem feedback_at (a : ℝ) (r : R) (z : Q) (p : Wave) :
    (feedback a r p).val z =
      (a:ℂ)^2 * ((avg ((r*nu z) * ((g z).v * invariant (g z))):ℂ) * p.val z) := by
  rw [feedback_exact,LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul,mult_apply]
  change (a:ℂ)^2 * ((avg (region.read z (Half.lapse r * (metric.v * invariant metric))):ℂ)
    * p.val z) = _
  rw [map_mul (region.read z),Half.read_lapse,map_mul (region.read z),read_v,read_invariant]
  rfl

#print axioms density_eq
#print axioms conformal_variation
#print axioms ricciPair_exact
#print axioms feedback_exact
#print axioms feedback_at
end ADM.Quantum.Response.Fourth
