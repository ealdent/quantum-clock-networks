import SliceSignedPatch

/-! # Paired normal commutators and one-site tests classify signed metric readings -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Signed
open Endpoint (Mean q halfSq)
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
open Cone ContinuousMeter Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : Ω → Frame} {D : Readout Ω E} {z : Jet}
  (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω)
open Endpoint (normalFamily NormalCommute)
variable {h : ℝ} {B : Surface → Op E} {𝒟 : Submodule ℂ (Surface → E)}
    {K : Module.End ℂ ↥𝒟} {P Q : Cov → Module.End ℂ ↥𝒟}
    (α : ∀ l, Acts F D l h B 𝒟 K (P l) (Q l))

open Endpoint.TwoSite
variable {x y : X} {U W : X → ℝ} {𝒟' : Submodule ℂ (Surface → E)}
    {J L : Module.End ℂ ↥𝒟'} (a : Closure F D h x y U W 𝒟' J L)
    (hp : Pulses U W x y) (o : ↥(Multi.common F) → Ω)

include a H hp in
theorem two_site_iff (hh : h ≠ 0) :
    (∀ u : ↥(Multi.common F), TiltTests α u (o u)) ↔ SharpHistory D F := by
  rw [← patch_iff H α o hh,and_iff_right (a.commute H hp hh)]

include a H hp o in
theorem two_site_all (hh : h ≠ 0) :
    (∀ Z ∈ Multi.common F, ∀ l μ u, (α l).test Z μ u = 0) ↔ SharpHistory D F := by
  rw [← all_iff H α o hh,and_iff_right (a.commute H hp hh)]

include a H hp in
theorem separating (hh : h ≠ 0) (hi : ∀ ξ η, SameHistory F ξ η → ξ = η) :
    (∀ u : ↥(Multi.common F), TiltTests α u (o u)) ↔ D.sharp = ⊤ := by
  rw [two_site_iff H α a hp o hh]
  exact ⟨fun he => top_unique (fun f _ => he f fun _ _ e => congrArg f (hi _ _ e)),
    fun he _ _ => by rw [he]; trivial⟩
#print axioms two_site_iff
#print axioms two_site_all
#print axioms separating

end Signed

end ADM.Slice
