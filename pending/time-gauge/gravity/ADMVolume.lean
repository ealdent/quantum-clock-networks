import ADMLocalMetric
import LocalGenerators

/-!
# Volume as a local integral on the full metric and scalar configuration space

The variation is computed against unrestricted symmetric changes of the
metric and unrestricted scalar changes. The transpose projection permits
recovery of the momentum on the entire packed field space.
-/

noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

/-- It suffices to test the Euler derivative against symmetric metric
    variations. Both momenta are already in the projected subspace. -/
theorem mom_of_symmetric (z : Q) (a : L) (p : Symbol.Field R) (hs : Sym p.1)
    (test : ∀ u : Symbol.Field R, Sym u.1 →
      avg (region.velocity z a (pack u)) = Symbol.test integral p u) :
    region.mom z a = pack p := by
  apply sub_eq_zero.mp
  apply pairing_separates
  intro v
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  have e := test (unpack (project region.flip v)) (project_sym v)
  rw [region.euler, ← pairing_pack, pack_unpack, ← pairing_project, ← pairing_project,
    region.projected (region.mom_symm z a), project_pack _ hs] at e
  exact e

def smearedVolume (f : R) : L := region.constant f * metric.v

theorem smeared_one : smearedVolume 1 = metric.v := by
  rw [smearedVolume, map_one, one_mul]

theorem volume_value (z : Q) (f : R) :
    region.calculus.value z (smearedVolume f) = avg (f * (g z).v) := by
  change avg (region.read z (smearedVolume f)) = _
  rw [smearedVolume, map_mul, Region.read_const, read_v]

theorem volume_add (z : Q) (f h : R) :
    region.calculus.value z (smearedVolume (f + h)) =
    region.calculus.value z (smearedVolume f) + region.calculus.value z (smearedVolume h) := by
  rw [volume_value, volume_value, volume_value, add_mul, map_add]

theorem volume_positive (z : Q) : 0 < region.calculus.value z metric.v := by
  rw [← smeared_one, volume_value, one_mul]
  exact avg_pos _ (g_positive z)

theorem volume_nonzero (z : Q) : region.calculus.value z metric.v ≠ 0 :=
  (volume_positive z).ne'

/-- The scalar momentum vanishes. The tensor momentum is a contravariant
    density, scaled by the fixed smearing f. -/
def volumeCovector (z : Q) (f : R) : Symbol.Field R :=
  ((f * half R * (g z).v) • (g z).b, 0)

theorem volume_symmetric (z : Q) (f : R) : Sym (volumeCovector z f).1 := by
  intro i j
  simp only [volumeCovector, Pi.smul_apply, (g z).sb i j]

theorem volume_contract (z : Q) (f : R) (u : Symbol.Field R) :
    Symbol.contract (volumeCovector z f) u = f * (g z).dv (both (g z).b u.1) := by
  simp only [Symbol.contract, volumeCovector, zero_mul, add_zero, scale_pair, Metric.dv]
  rw [pair_both _ _ _ (g z).sb, pair_comm u.1, both_act, sym_transpose (g z).sb,
    ← act_assoc, (g z).inverse, delta_act]
  ring

theorem volume_mom (z : Q) (f : R) :
    region.mom z (smearedVolume f) = pack (volumeCovector z f) := by
  apply mom_of_symmetric _ _ _ (volume_symmetric z f)
  intro u hu
  rw [smearedVolume, Region.velocity_mul, Region.velocity_const, Region.read_const,
    zero_mul, zero_add, velocity_v, project_pack _ hu, unpack_pack, Symbol.test,
    volume_contract]
  rfl

theorem metric_volume_mom (z : Q) :
    region.mom z metric.v = pack (volumeCovector z 1) := by
  simpa only [smeared_one] using volume_mom z 1

/-- Integration by parts for an arbitrary shift evaluated at a configuration. -/
theorem volume_flow (z : Q) (f : R) (X : I → R) :
    pairing (region.mom z (smearedVolume f)) (pack (Symbol.v (g z) (phi z) X)) =
      -region.calculus.value z (smearedVolume (chart.dir X f)) := by
  rw [volume_mom, pairing_pack, Symbol.test, volume_contract, volume_value]
  change integral.avg (f * (g z).dv ((g z).shiftT X)) = _
  rw [Metric.vol_rate]
  exact smear_density chart X integral (g z).v f

#print axioms mom_of_symmetric
#print axioms volume_value
#print axioms volume_add
#print axioms volume_positive
#print axioms volume_nonzero
#print axioms volume_contract
#print axioms volume_mom
#print axioms metric_volume_mom
#print axioms volume_flow
end ADM.Quantum
