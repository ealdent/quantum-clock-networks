import SliceAdmissibleActionOne
import SliceAdmissibleActionTwo
import SliceSignedReconstruct

/-! # One-site closure on actual admissible slices and its jet law -/
noncomputable section
namespace ADM.Slice.LocalAction
open Filter Set Pair
open ContinuousMeter (Readout Admissible Along mark mark_deriv N SmoothFamily admissible_line)
open Endpoint.TwoSite (Fits FitsAt Pulses probe probe_flat probe_swap inner_along)
open Sample.Binary (site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {F : Ω → Frame} {D : Readout Ω E}
  {x y : X} {P Q : X → ℝ} {A : Surface} {U : Set Surface} {μ ν : V →L[ℝ] ℝ}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟} {h : ℝ}
  {l : Cov} {B : Surface → Op E}


section
variable (α : Acts U F D P h B 𝒟 K L R)
include α

theorem Acts.reverse_mark (H : SmoothFamily F) (hU : A ∈ U) (ha : Admissible F A)
    (hp : Pulse P l) (hP : Stays U F A P)
    {p u : C(Ω,ℝ)} (hm : ∀ η ξ, μ (fderiv ℝ (F ξ).n (jet A 0)
      (0,l.smulRight ((F η).n (jet A 0)))) = p η * u ξ) (v : E) :
    (L (K (α.center (A 0) μ v))).val A =
      (-(h:ℂ)^2) • D.avg p (D.avg u v) := by
  rw [α.pulse _ _ hU ha _ _ (α.cross_along H ha hp hP hm v),map_smul,smul_smul]
  congr 1
  linear_combination (h:ℂ)^2 * Complex.I_sq

/-- The local defect is computed from the two independent readings and
the raised row. This formula does not assume a relation among them. -/
theorem Acts.bracket (H : SmoothFamily F) (hU : A ∈ U) (ha : Admissible F A)
    (hp : Pulse P l) (h1 : Stays U F A 1) (hP : Stays U F A P)
    {X Y W : C(Ω,ℝ)} (hm : ∀ η ξ, μ (fderiv ℝ (F ξ).n (jet A 0)
      (0,l.smulRight ((F η).n (jet A 0)))) = X η * Y ξ)
    (hw : ∀ ξ, μ ((jet A 0).2 ((F ξ).up (jet A 0) l)) = W ξ) (v : E) :
    α.test A μ v = (h:ℂ)^2 • ((D.avg X * D.avg Y - D.avg W) v) := by
  change (K (L (α.center (A 0) μ v))).val A - (L (K (α.center (A 0) μ v))).val A -
    (R (α.center (A 0) μ v)).val A = _
  rw [α.first_mark H hU ha hp h1,α.reverse_mark H hU ha hp hP hm v,
    α.right_mark hU ha hp hw v]
  simp [smul_sub]

theorem Acts.test_zero_iff (H : SmoothFamily F) (hU : A ∈ U) (ha : Admissible F A)
    (hh : h ≠ 0) (hp : Pulse P l) (h1 : Stays U F A 1) (hP : Stays U F A P)
    {X Y W : C(Ω,ℝ)} (hm : ∀ η ξ, μ (fderiv ℝ (F ξ).n (jet A 0)
      (0,l.smulRight ((F η).n (jet A 0)))) = X η * Y ξ)
    (hw : ∀ ξ, μ ((jet A 0).2 ((F ξ).up (jet A 0) l)) = W ξ) :
    (∀ v, α.test A μ v = 0) ↔ D.avg X * D.avg Y = D.avg W := by
  constructor
  · intro hv
    apply ContinuousLinearMap.ext
    intro v
    have hx := hv v
    rw [α.bracket H hU ha hp h1 hP hm hw] at hx
    exact sub_eq_zero.mp ((smul_eq_zero.mp hx).resolve_left
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh)))
  intro he v
  rw [α.bracket H hU ha hp h1 hP hm hw,he,sub_self,ContinuousLinearMap.zero_apply,smul_zero]

end

/-- Domain, generators, lapse profile and correction may all vary with
the prescribed covector. Only one admissible reference surface is used. -/
theorem lawAt (H : SmoothFamily F) (hU : A ∈ U) (ha : Admissible F A)
    (hh : h ≠ 0) (h1 : Stays U F A 1)
    (he : ∀ l : Cov, ∃ (P : X → ℝ) (B : Surface → Op E)
      (𝒟 : Submodule ℂ (Surface → E)) (K L R : Module.End ℂ ↥𝒟),
        Pulse P l ∧ Stays U F A P ∧
          ∃ α : Acts U F D P h B 𝒟 K L R, ∀ μ v, α.test A μ v = 0) :
    LawAt F D (jet A 0) := by
  intro l μ X Y W hm hw
  obtain ⟨P,B,𝒟,K,L,R,hp,hP,α,hα⟩ := he l
  exact (α.test_zero_iff H hU ha hh hp h1 hP hm hw).mp (hα μ)

/-- Sufficiency for every test on a given surface follows from the
geometric factorization of the mixed variation, with no sign restriction. -/
theorem LawAt.test (hz : LawAt F D (jet A 0)) (H : SmoothFamily F)
    (hU : A ∈ U) (ha : Admissible F A) (α : Acts U F D P h B 𝒟 K L R)
    (hp : Pulse P l) (h1 : Stays U F A 1) (hP : Stays U F A P)
    (μ : V →L[ℝ] ℝ) (v : E) : α.test A μ v = 0 := by
  obtain ⟨p,u,hm⟩ : ∃ p u : C(Ω,ℝ), ∀ η ξ, μ (fderiv ℝ (F ξ).n (jet A 0)
      (0,l.smulRight ((F η).n (jet A 0)))) = p η * u ξ := by
    cases isEmpty_or_nonempty Ω with
    | inl hΩ => exact ⟨0,0,fun η => isEmptyElim η⟩
    | inr hΩ =>
      obtain ⟨ξ₀⟩ := hΩ
      exact ⟨_,_,Signed.normal_factor H ha.2 ξ₀ l μ⟩
  have hw (ξ : Ω) : μ ((jet A 0).2 ((F ξ).up (jet A 0) l)) = (p*u) ξ := by
    rw [ContinuousMap.mul_apply,← hm,Sample.Binary.mixed_normal (ha.2 ξ)]
    change μ ((jet A 0).2 ((F ξ).up (jet A 0) l)) =
      μ ((jet A 0).2 (Cone.timeForm (F ξ) (jet A 0) ((F ξ).n (jet A 0)) •
        (F ξ).up (jet A 0) l))
    rw [Cone.timeForm_normal (ha.2 ξ),one_smul]
  rw [α.bracket H hU ha hp h1 hP hm hw,hz l μ p u _ hm hw,sub_self,
    ContinuousLinearMap.zero_apply,smul_zero]

#print axioms Acts.bracket
#print axioms Acts.test_zero_iff
#print axioms lawAt
#print axioms LawAt.test

end ADM.Slice.LocalAction
