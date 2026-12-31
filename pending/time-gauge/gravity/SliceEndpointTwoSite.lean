import SliceEndpointTwoSiteSurface
import SliceEndpointTwoSiteOrder
import SliceEndpointPatch

/-! # First-order two-site closure supplies the common normal commutation hypothesis -/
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

variable {f : Frame} {S : Finset X} {z z' : Jet}

omit [CompleteSpace E] in
/-- The usual section domain already contains all the tests. -/
theorem probe_mem (f : Frame) (hx : x ∈ S) (hy : y ∈ S)
    (A : Surface) (μ ν : V →L[ℝ] ℝ) (v : E) :
    probe x y A μ ν v ∈ domain f S E := by
  change Test f S (probe x y A μ ν v)
  unfold probe
  simpa only [reading,smul_smul,map_sub] using
    (((Test.const f S v).multiply A hy ν).multiply A hx μ)

omit [CompactSpace Ω] in
/-- When a common-patch frame is available, our two-site condition is
exactly the standard local admissibility condition. -/
theorem fits_iff_good (H : SmoothFamily F) (hf : f.dom = Multi.common F)
    (hs : ∀ p, p ∈ S ↔ p = x ∨ p = y) :
    Fits F x y A ↔ Good f S A := by
  constructor
  · intro ha p hp
    have hr : FitsAt F p A := by rcases (hs p).mp hp with rfl | rfl; exact ha.1; exact ha.2
    simpa only [hf] using hr.germ H
  · intro hg
    have hp (p : X) (h : p ∈ S) : FitsAt F p A :=
      ⟨hg.regular p h, hf ▸ hg.mem h⟩
    exact ⟨hp x ((hs x).mpr (Or.inl rfl)), hp y ((hs y).mpr (Or.inr rfl))⟩

omit [CompactSpace Ω] [TopologicalSpace Ω] in
theorem realize_fits (hp : Pulses P Q x y) (hz : z ∈ Multi.common F)
    (hz' : z' ∈ Multi.common F) : Fits F x y (realize P Q x y z z') := by
  have hd := realize_smooth hp z z'
  obtain ⟨hx,hy⟩ := realize_jets hp z z'
  exact ⟨⟨Eventually.of_forall (fun _ => hd.contDiffAt),hx.symm ▸ hz⟩,
    ⟨Eventually.of_forall (fun _ => hd.contDiffAt),hy.symm ▸ hz'⟩⟩

/-- Independent jets are realized on the same smooth surface. Neither
the two events nor their tangent planes need to agree. -/
theorem normalCommute (H : SmoothFamily F) (hp : Pulses P Q x y)
    {k : ℂ} (hk : k ≠ 0)
    (hK : Rule F D x y K k (fun ξ => deform (F ξ) P 0))
    (hL : Rule F D x y L k (fun ξ => deform (F ξ) Q 0))
    (hf : Flat F x y (K * L - L * K))
    (hs : ∀ A, Fits F x y A → ∀ μ ν (v : E), probe x y A μ ν v ∈ 𝒟) :
    NormalCommute D F := by
  intro z hz z' hz' μ ν
  have ha := realize_fits hp hz hz'
  have hc := commute_at H hp ha hk hK hL hf (hs _ ha μ ν)
  obtain ⟨hx,hy⟩ := realize_jets hp z z'
  rwa [hx,hy] at hc

theorem Closure.commute (a : Closure F D h x y P Q 𝒟 K L) (H : SmoothFamily F)
    (hp : Pulses P Q x y) (hh : h ≠ 0) : NormalCommute D F :=
  normalCommute H hp (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hh)) a.first a.second a.bracket.flat a.products

/-- In particular no test-membership assumption is needed when the
generators already act on the standard smooth section domain. -/
theorem domain_commute (H : SmoothFamily F) (hp : Pulses P Q x y)
    (hx : x ∈ S) (hy : y ∈ S) {K L : Module.End ℂ ↥(domain f S E)}
    {k : ℂ} (hk : k ≠ 0)
    (hK : Rule F D x y K k (fun ξ => deform (F ξ) P 0))
    (hL : Rule F D x y L k (fun ξ => deform (F ξ) Q 0))
    (hf : Flat F x y (K * L - L * K)) : NormalCommute D F :=
  normalCommute H hp hk hK hL hf (fun A _ => probe_mem f hx hy A)

theorem mask_commute {i : Fin 3} (hi : Real.cos (x i - y i) ≠ 1)
    (H : SmoothFamily F) (hh : h ≠ 0)
    (a : Closure F D h x y (mask x y i) (1 - mask x y i) 𝒟 K L) :
    NormalCommute D F := a.commute H (mask_pulses hi) hh

/-- One pair of smooth periodic lapse probes suffices on any pair of
distinct points of the spatial torus. -/
theorem periodic_test (hxy : SlopeSeparated x y) (H : SmoothFamily F) (hh : h ≠ 0)
    (he : ∀ P Q, Pulses P Q x y → periodic P → periodic Q →
      ∃ (𝒟 : Submodule ℂ (Surface → E)) (K L : Module.End ℂ ↥𝒟), Closure F D h x y P Q 𝒟 K L) :
    NormalCommute D F := by
  obtain ⟨P,Q,hp,h₁,h₂⟩ := pulses_exist hxy
  obtain ⟨_,_,_,a⟩ := he P Q hp h₁ h₂
  exact a.commute H hp hh

/-- Under two-site closure, the remaining one-site tests are equivalent
to sharpness on the functions that see the marked metric. -/
theorem Closure.patch (a : Closure F D h x y P Q 𝒟 K L) (H : SmoothFamily F)
    (hp : Pulses P Q x y) (hh : h ≠ 0)
    {B : Surface → Op E} {𝒟' : Submodule ℂ (Surface → E)}
    {J : Module.End ℂ ↥𝒟'} {U W : Cov → Module.End ℂ ↥𝒟'}
    (α : ∀ l, Acts F D l h B 𝒟' J (U l) (W l))
    (o : ↥(Multi.common F) → Ω)
    (ho : ∀ u : ↥(Multi.common F), ∀ ξ, 0 < Cone.timeForm (F (o u)) u ((F ξ).n u)) :
    (∀ u : ↥(Multi.common F), SixCurves α u (o u)) ↔ SharpMetric D F := by
  rw [← patch_iff H α o ho hh, and_iff_right (a.commute H hp hh)]

#print axioms fits_iff_good
#print axioms normalCommute
#print axioms Closure.commute
#print axioms domain_commute
#print axioms periodic_test
#print axioms Closure.patch
end ADM.Slice.Endpoint.TwoSite
