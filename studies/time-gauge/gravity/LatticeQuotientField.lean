import LatticeQuotientEnergy

/-! Equivariance on every chart overlap. Differentiating the translated
Hamiltonian in its open domain avoids an invariant-box hypothesis. -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Filter Set
open LocalHessian (phase)
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

variable {S : Finset Site} {s c : ℝ}

def turn (v : Input S) : Input S := (0, -v.2.2, v.2.1)

theorem act_turn (a : Point) (v : Input S) : act a (turn v) = turn (act a v) := by
  have he : orbit a (-v.2.2) = - orbit a v.2.2 := by
    simpa only [neg_one_smul] using orbit_smul a (-1) v.2.2
  simp only [act_apply,action,turn,he]

theorem euclidean_canonical (κ : ℝ) (H : Input S → ℝ) (x v : Input S) :
    euclidean S (canonicalField κ H x) v = v.1 + κ * fderiv ℝ H x (turn v) := by
  rw [euclidean_apply,turn, ← canonicalField_pair]
  change 1 * v.1 + _ + _ = _
  rw [one_mul, add_assoc, dotCoord, dotCoord, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Pi.neg_apply]
  ring

variable (u : Chart S s c) {x : Input S}

theorem Chart.fderiv_act (a : Point) (hx : Inside s u.t x) (ha : Inside s u.t (act a x))
    (v : Input S) : fderiv ℝ u.H (act a x) (act a v) = fderiv ℝ u.H x v := by
  have ht := (act a).continuous.continuousAt (x:=x)
  have hg : u.H ∘ (act a) =ᶠ[𝓝 x] u.H := by
    filter_upwards [hx.nhds, ht.preimage_mem_nhds ha.nhds] with y hy hz
    exact u.invariant_on a hy hz
  have hH := (u.smooth_at ha).differentiableAt (by simp)
  have he := (hH.hasFDerivAt.comp x (act a).hasFDerivAt).fderiv
  rw [hg.fderiv_eq] at he
  exact (DFunLike.congr_fun he v).symm

theorem Chart.field_act (a : Point) (hx : Inside s u.t x) (ha : Inside s u.t (act a x))
    (κ : ℝ) : canonicalField κ u.H (act a x) = act a (canonicalField κ u.H x) := by
  let z := canonicalField κ u.H (act a x) - act a (canonicalField κ u.H x)
  have hf (v : Input S) : euclidean S z (act a v) = 0 := by
    unfold z
    rw [map_sub, ContinuousLinearMap.sub_apply, euclidean_act, euclidean_canonical,
      euclidean_canonical, ← act_turn, u.fderiv_act a hx ha]
    exact sub_self _
  have h := hf (act (-a) z)
  rw [act_comp, add_neg_cancel, act_zero] at h
  exact sub_eq_zero.mp ((euclidean_zero z).mp h)

#print axioms Chart.field_act
end ADM.Quantum.LatticeChart
