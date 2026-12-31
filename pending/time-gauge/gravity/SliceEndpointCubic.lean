import SliceEndpointScalarize
import SliceEndpointMoment

/-! # Lifting the scalar moment identity without a joint eigenbasis -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint
open Pair ContinuousMeter
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]
  (D : Readout Ω E) (S : Set C(Ω,ℝ)) (p : Band Ω)
  {φ : Op E →L[ℝ] ℝ}


theorem detect_cubic (hc : ∀ f ∈ S, ∀ g ∈ S, Commute (D.avg f) (D.avg g))
    {A B J K : Op E} (ha : A ∈ readAlgebra D S) (hb : B ∈ readAlgebra D S)
    (hj : J ∈ readAlgebra D S) (hk : K ∈ readAlgebra D S)
    (h : ∀ φ : Op E →L[ℝ] ℝ, φ 1 = 1 →
      (∀ V : Op E, (∀ x : E, 0 ≤ (⟪x,V x⟫_ℂ).re) → 0 ≤ φ V) →
      (∀ U ∈ readAlgebra D S, ∀ V : Op E, φ (U*V) = φ U * φ V ∧ φ (V*U) = φ V * φ U) →
      φ A * φ B * φ K = 4*(φ A*(φ J*φ J)) + (φ B)^3) :
    A*B*K = (4:ℝ) • (A*(J*J)) + B^3 := by
  let R := readAlgebra D S
  have hab := R.mul_mem ha hb
  have ht := R.sub_mem (R.mul_mem hab hk)
    (R.add_mem (R.smul_mem (R.mul_mem ha (R.mul_mem hj hj)) (4:ℝ)) (R.pow_mem hb 3))
  by_contra hn
  obtain ⟨φ,h1,hm,hp,hv⟩ := read_character D S hc ht (sub_ne_zero.mpr hn)
  have hφ := h φ h1 hp hv
  have he : φ (A*B*K - ((4:ℝ) • (A*(J*J)) + B^3)) = 0 := by
    rw [map_sub,map_add,map_smul,smul_eq_mul,(hv _ hab _).1,(hv _ ha _).1,
      (hv _ ha _).1,(hv _ hj _).1,show B^3 = B * (B*B) by rw [show 3 = 2+1 from rfl,pow_succ',sq],
      (hv _ hb _).1,(hv _ hb _).1]
    linarith
  rw [he,abs_zero] at hm
  exact hn (sub_eq_zero.mp (norm_eq_zero.mp hm.symm))

theorem band_moments (hc : ∀ f ∈ S, ∀ g ∈ S, Commute (D.avg f) (D.avg g))
    (hs : p.NormalReadings S) (hl : p.Law D.avg) :
    p.widthSq ∈ D.sharp ∧ p.mid ∈ D.sharp ∧ p.r ∈ D.sharp := by
  obtain ⟨ha,hb,hj,hk⟩ := Band.read_coefficients D S p hs
  refine moment_sharp D p.pos p.width_pos (commute_in_readings D S hc hb hj)
    (detect_cubic D S hc ha hb hj hk ?_) (p.at_origin hl)
  intro φ h1 hp hv
  exact (asMean D h1 hp).cubic p (asMean_law D S p h1 hp hv hs hl)
#print axioms detect_cubic
#print axioms band_moments

end Endpoint

end ADM.Slice
