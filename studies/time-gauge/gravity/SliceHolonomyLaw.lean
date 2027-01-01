import SliceHolonomyBracket
import SliceEventsRegularBase

/-! # Intrinsic jet law on a single surface -/
noncomputable section
namespace ADM.Slice.Holonomy
open Pair Filter Set
open ContinuousMeter (Readout N SmoothFamily)
open Endpoint.TwoSite (FitsAt Pulses periodic)
open LocalAction (ClassData Stays LawAt)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1700000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A G C : Surface} {U : Set Surface}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟}
  {x y : X} {P Q : X → ℝ} {l : Cov} {μ ν : V →L[ℝ] ℝ} {v : E}
variable {T : Transport E}
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [CompleteSpace E]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E}
  {k : ℂ} {h : ℝ} {p u : C(Ω,ℝ)}

/-- Only the domains at zero covector are tested along constant changes
of the event. The normal and spatial operators need no common domain
across different marks. -/
structure Marks (T : Transport E) (U : Set Surface) (F : Ω → Frame)
    (M : Surface → X → Readout Ω E) (h : ℝ) where
  atSite : ∀ x l, Marked T U F M h x l
  zeros : ∀ x A, A ∈ U →
    Fades (atSite x 0).domain A (𝓝 (0:V)) (fun d y => A y + d)

namespace Marks

variable (r : Marks T U F M h)

def Central : Prop := ∀ x l, (r.atSite x l).Central

def Exact : Prop :=
  ∀ A, ∀ ha : A ∈ U, ∀ x l μ v, (r.atSite x l).test ha μ v = 0

theorem lawAt (c : ClassData U F) (H : SmoothFamily F) (hc : T.Coherent U M)
    (hh : h ≠ 0) (hj : r.Central) (he : r.Exact) (ha : A ∈ U) (x : X) :
    LawAt F (M A x) (jet A x) := by
  intro l μ p u w hm hw
  ext v
  have hv := he A ha x l μ v
  have hJ := DFunLike.congr_fun (hj x l A ha μ).eq v
  change (M A x).avg (N F μ (jet A x)) ((r.atSite x l).vertical ha v) =
    (r.atSite x l).vertical ha ((M A x).avg (N F μ (jet A x)) v) at hJ
  rw [(r.atSite x l).bracket c H hc ha hm hw,hJ,sub_self,smul_zero,add_zero] at hv
  exact sub_eq_zero.mp ((smul_eq_zero.mp hv).resolve_left
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh)))

/-- Once all the jet laws hold, exactness of the marked tests is equivalent
to the centralizer condition on the vertical response. -/
theorem exact_iff_central (c : ClassData U F) (H : SmoothFamily F) (hc : T.Coherent U M)
    (hh : h ≠ 0) (hl : ∀ A ∈ U, ∀ x, LawAt F (M A x) (jet A x)) :
    r.Exact ↔ r.Central := by
  have hk := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hh)
  have aux (A : Surface) (ha : A ∈ U) (x : X) (l : Cov) (μ : V →L[ℝ] ℝ) (v : E) :
      (r.atSite x l).test ha μ v = 0 ↔
      (M A x).avg (N F μ (jet A x)) ((r.atSite x l).vertical ha v) =
        (r.atSite x l).vertical ha ((M A x).avg (N F μ (jet A x)) v) := by
    have hz := c.common A ha x
    obtain ⟨p,u,hm⟩ : ∃ p u : C(Ω,ℝ), ∀ η ξ, μ (fderiv ℝ (F ξ).n (jet A x)
        (0,l.smulRight ((F η).n (jet A x)))) = p η * u ξ := by
      cases isEmpty_or_nonempty Ω with
      | inl hΩ => exact ⟨0,0,fun η => isEmptyElim η⟩
      | inr hΩ =>
        obtain ⟨ξ₀⟩ := hΩ
        exact ⟨_,_,Signed.normal_factor H hz ξ₀ l μ⟩
    have hw (ξ : Ω) : μ ((jet A x).2 ((F ξ).up (jet A x) l)) = (p*u) ξ := by
      rw [ContinuousMap.mul_apply,← hm,Sample.Binary.mixed_normal (hz ξ)]
      change _ = μ ((jet A x).2 (Cone.timeForm (F ξ) (jet A x) ((F ξ).n (jet A x)) •
        (F ξ).up (jet A x) l))
      rw [Cone.timeForm_normal (hz ξ),one_smul]
    rw [(r.atSite x l).bracket c H hc ha hm hw,hl A ha x l μ p u _ hm hw,
      sub_self,ContinuousLinearMap.zero_apply,smul_zero,zero_add,smul_eq_zero]
    exact (or_iff_right hk).trans sub_eq_zero
  constructor
  · intro he x l A ha μ
    change _ * _ = _ * _
    exact LinearMap.ext fun v => (aux A ha x l μ v).mp (he A ha x l μ v)
  · intro hj A ha x l μ v
    exact (aux A ha x l μ v).mpr (DFunLike.congr_fun (hj x l A ha μ).eq v)

end Marks

theorem Transport.Coherent.lawAt (hc : T.Coherent U M) (ha : A ∈ U) (hg : G ∈ U)
    (he : A x = G y) {z : Jet} (hl : LawAt F (M G y) z) :
    LawAt F (M A x) z := by
  intro l μ p u w hm hw
  rw [← hc.eq ha hg he p,← hc.eq ha hg he u,← hc.eq ha hg he w,← T.across_mul,
    hl l μ p u w hm hw]

#print axioms Marks.lawAt
#print axioms Marks.exact_iff_central
#print axioms Transport.Coherent.lawAt
end ADM.Slice.Holonomy
