import SliceEndpointTwoSiteProduct

/-! # Ordered two-generator response and commutation at a fixed pair of sites -/
noncomputable section
namespace ADM.Slice.Endpoint.TwoSite

open Filter Set ContinuousMeter Pair
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {F : Ω → Frame} {D : Readout Ω E}
  {x y : X} {P Q : X → ℝ} {A U : Surface} {μ ν : V →L[ℝ] ℝ}
  {𝒟 : Submodule ℂ (Surface → E)} {K L : Module.End ℂ ↥𝒟} {h : ℝ}

variable {Ψ : ↥𝒟} {v : E} {k : ℂ}

/-- The two mixed partials are ordered products, with no commutation assumed. -/
theorem ordered (H : SmoothFamily F) (hp : Pulses P Q x y) (ha : Fits F x y A)
    (hK : Rule F D x y K k (fun ξ => deform (F ξ) P 0))
    (hL : Rule F D x y L k (fun ξ => deform (F ξ) Q 0))
    (hv : Ψ.val = probe x y A μ ν v) :
    (K (L Ψ)).val A =
      (k*k) • ((D.avg (N F μ (jet A x)) * D.avg (N F ν (jet A y))) v) := by
  have hz : (L Ψ).val A = 0 :=
    hL.flat Ψ A ha (by simp [hv,probe]) (fun U => by rw [hv]; exact probe_flat _ _ _ _ _ _ _)
  obtain ⟨B,hB⟩ := hK
  rw [hB (L Ψ) A ha _ _ (outer_along H hp ha hL hv),hz,map_zero,add_zero,map_smul,smul_smul]
  rfl

/-- First-order closure alone forces commutation. The bracket rule need only
annihilate sections with zero value and zero first variations. -/
theorem commute_at (H : SmoothFamily F) (hp : Pulses P Q x y) (ha : Fits F x y A)
    (hk : k ≠ 0)
    (hK : Rule F D x y K k (fun ξ => deform (F ξ) P 0))
    (hL : Rule F D x y L k (fun ξ => deform (F ξ) Q 0))
    (hf : Flat F x y (K * L - L * K))
    (hs : ∀ v : E, probe x y A μ ν v ∈ 𝒟) :
    Commute (D.avg (N F μ (jet A x))) (D.avg (N F ν (jet A y))) := by
  change _ * _ = _ * _
  apply ContinuousLinearMap.ext
  intro v
  let Ψ : ↥𝒟 := ⟨_,hs v⟩
  have hr := hf Ψ A ha (by simp [Ψ,probe]) (fun U => probe_flat _ _ _ _ _ _ _)
  change (K (L Ψ)).val A - (L (K Ψ)).val A = 0 at hr
  have hv : Ψ.val = probe x y A μ ν v := rfl
  have hv' := hv.trans (probe_swap x y A μ ν v)
  have hs' : Fits F y x A := ha.symm
  rw [ordered H hp ha hK hL hv, ordered H hp.swap hs' hL.swap hK.swap hv',←smul_sub] at hr
  exact sub_eq_zero.mp ((smul_eq_zero.mp hr).resolve_left (mul_ne_zero hk hk))

#print axioms ordered
#print axioms commute_at
end ADM.Slice.Endpoint.TwoSite
