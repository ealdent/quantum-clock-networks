import TorusCanonicalRotationLift
import TorusCanonicalRelational
import TorusQuadraticMatrix

/-! # Finite signed occupation projections on the complete radiative space -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (neutral End AllOcc momentum ket)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode slots allSlots)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000
variable {E : Fock.Lift.Scheme} {K K' : Set Fock.Space} {ε C : ℝ}

/-- The bijection with signed, nonzero, two-polarization waves promotes
the full wave basis to a Hilbert basis of the radiative space. -/
def waveBasis : HilbertBasis (Multiset WaveMode) ℂ Fock.Space :=
  ⟨Fock.tower.symm.trans (basis WaveMode).repr⟩

theorem waveBasis_apply (μ : Multiset WaveMode) :
    waveBasis μ = Fock.tower (basis WaveMode μ) := by
  refine ext_inner_right ℂ fun x => ?_
  rw [← HilbertBasis.repr_apply_apply]
  change (basis WaveMode).repr (Fock.tower.symm x) μ = _
  rw [HilbertBasis.repr_apply_apply,
    ← Fock.tower.inner_map_map (basis WaveMode μ) (Fock.tower.symm x),
    Fock.tower.apply_symm_apply]

variable (L : Finset (Multiset WaveMode))

def carrierCut : Fock.Space →L[ℂ] Fock.Space :=
  ∑ μ ∈ L, (innerSL ℂ (waveBasis μ)).smulRight (waveBasis μ)

theorem carrierCut_apply (x : Fock.Space) :
    carrierCut L x = ∑ μ ∈ L, ⟪waveBasis μ,x⟫_ℂ • waveBasis μ := by
  rw [carrierCut,ContinuousLinearMap.sum_apply]
  rfl

theorem carrierCut_sum (x : Fock.Space) :
    carrierCut L x = ∑ μ : L, ⟪waveBasis μ.val,x⟫_ℂ • waveBasis μ.val := by
  rw [carrierCut_apply]
  exact (Finset.sum_coe_sort L (fun μ => ⟪waveBasis μ,x⟫_ℂ • waveBasis μ)).symm

theorem carrierCut_norm (x : Fock.Space) : ‖carrierCut L x‖ ≤ ‖x‖ := by
  rw [carrierCut_apply]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  exact (waveBasis.orthonormal.orthogonalFamily.norm_sum
    (fun μ => ⟪waveBasis μ,x⟫_ℂ) L).trans_le (waveBasis.orthonormal.sum_inner_products_le x)

theorem carrierCut_tendsto (x : Fock.Space) :
    Tendsto (fun L => carrierCut L x) atTop (𝓝 x) := by
  have h : Tendsto (fun L : Finset (Multiset WaveMode) =>
      ∑ μ ∈ L, waveBasis.repr x μ • waveBasis μ) atTop (𝓝 x) := waveBasis.hasSum_repr x
  simpa only [carrierCut_apply,HilbertBasis.repr_apply_apply] using h

theorem carrierCut_compact (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ x ∈ K, ‖carrierCut L x - x‖ < ε := by
  obtain ⟨D,_,hD,hcover⟩ := hK.finite_cover_balls (show 0 < ε/4 by positivity)
  filter_upwards [(eventually_all_finite hD).mpr (fun x _ =>
    Metric.tendsto_nhds.mp (carrierCut_tendsto x) _ (half_pos he))] with L hL x hx
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hcover hx)
  have hu := hL z hz
  have hd := Metric.mem_ball.mp hxz
  have h := (dist_triangle (carrierCut L x) (carrierCut L z) x).trans
    (add_le_add le_rfl (dist_triangle (carrierCut L z) z x))
  rw [dist_comm z x] at h
  simp only [dist_eq_norm] at h hu hd
  rw [← map_sub] at h
  linarith only [h,hu,hd,carrierCut_norm L (x-z)]

#print axioms waveBasis_apply
#print axioms carrierCut_norm
#print axioms carrierCut_tendsto
#print axioms carrierCut_compact

end ADM.Quantum.Osgood.Quadratic.Canonical
