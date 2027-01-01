import SliceEventsActionOne
import SliceEventsActionTwo

/-! # Exact mark tests characterize the jet law at the actual spacetime event -/
noncomputable section
namespace ADM.Slice.Events
open Filter Set Pair
open ContinuousMeter (Readout Along N SmoothFamily)
open Endpoint.TwoSite (FitsAt Pulses probe probe_flat probe_swap inner_along periodic)
open LocalAction (LawAt Stays ClassData Flat)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {F : Ω → Frame} {D : V → Readout Ω E}
  {x y : X} {P Q : X → ℝ} {A : Surface} {U : Set Surface} {μ ν : V →L[ℝ] ℝ}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟} {h : ℝ}
  {l : Cov} {B : Surface → Op E} {k : ℂ}


section
variable (α : Acts U F D x Q P h B 𝒟 K L R)
include α

theorem Acts.reverse_mark (H : SmoothFamily F) (hU : A ∈ U) (ha : FitsAt F x A)
    (hp : Pulse x Q P l) (hP : Stays U F A P)
    {p u : C(Ω,ℝ)} (hm : ∀ η ξ, μ (fderiv ℝ (F ξ).n (jet A x)
      (0,l.smulRight ((F η).n (jet A x)))) = p η * u ξ) (v : E) :
    (L (K (α.center (A x) μ v))).val A =
      (-(h:ℂ)^2) • (D (A x)).avg p ((D (A x)).avg u v) := by
  rw [α.pulse _ _ hU ha _ _ (α.cross_along H ha hp hP hm v),map_smul,smul_smul]
  congr 1
  linear_combination (h:ℂ)^2 * Complex.I_sq

/-- The local defect is computed from the two independent readings and
the raised row. This formula does not assume a relation among them. -/
theorem Acts.bracket (H : SmoothFamily F) (hU : A ∈ U) (ha : FitsAt F x A)
    (hp : Pulse x Q P l) (h1 : Stays U F A Q) (hP : Stays U F A P)
    {X Y W : C(Ω,ℝ)} (hm : ∀ η ξ, μ (fderiv ℝ (F ξ).n (jet A x)
      (0,l.smulRight ((F η).n (jet A x)))) = X η * Y ξ)
    (hw : ∀ ξ, μ ((jet A x).2 ((F ξ).up (jet A x) l)) = W ξ) (v : E) :
    α.test A μ v = (h:ℂ)^2 • (((D (A x)).avg X * (D (A x)).avg Y - (D (A x)).avg W) v) := by
  change (K (L (α.center (A x) μ v))).val A - (L (K (α.center (A x) μ v))).val A -
    (R (α.center (A x) μ v)).val A = _
  rw [α.first_mark H hU ha hp h1,α.reverse_mark H hU ha hp hP hm v,
    α.right_mark hU ha hp hw v]
  simp [smul_sub]

theorem Acts.test_zero_iff (H : SmoothFamily F) (hU : A ∈ U) (ha : FitsAt F x A)
    (hh : h ≠ 0) (hp : Pulse x Q P l) (h1 : Stays U F A Q) (hP : Stays U F A P)
    {X Y W : C(Ω,ℝ)} (hm : ∀ η ξ, μ (fderiv ℝ (F ξ).n (jet A x)
      (0,l.smulRight ((F η).n (jet A x)))) = X η * Y ξ)
    (hw : ∀ ξ, μ ((jet A x).2 ((F ξ).up (jet A x) l)) = W ξ) :
    (∀ v, α.test A μ v = 0) ↔ (D (A x)).avg X * (D (A x)).avg Y = (D (A x)).avg W := by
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
theorem lawAt (H : SmoothFamily F) (hU : A ∈ U) (ha : FitsAt F x A)
    (hh : h ≠ 0)
    (he : ∀ l : Cov, ∃ (Q P : X → ℝ) (B : Surface → Op E)
      (𝒟 : Submodule ℂ (Surface → E)) (K L R : Module.End ℂ ↥𝒟),
        Pulse x Q P l ∧ Stays U F A Q ∧ Stays U F A P ∧
          ∃ α : Acts U F D x Q P h B 𝒟 K L R, ∀ μ v, α.test A μ v = 0) :
    LawAt F (D (A x)) (jet A x) := by
  intro l μ X Y W hm hw
  obtain ⟨Q,P,B,𝒟,K,L,R,hp,h1,hP,α,hα⟩ := he l
  exact (α.test_zero_iff H hU ha hh hp h1 hP hm hw).mp (hα μ)

/-- Sufficiency for every test on a given surface follows from the
geometric factorization of the mixed variation, with no sign restriction. -/
theorem test_of_lawAt (hz : LawAt F (D (A x)) (jet A x)) (H : SmoothFamily F)
    (hU : A ∈ U) (ha : FitsAt F x A) (α : Acts U F D x Q P h B 𝒟 K L R)
    (hp : Pulse x Q P l) (h1 : Stays U F A Q) (hP : Stays U F A P)
    (μ : V →L[ℝ] ℝ) (v : E) : α.test A μ v = 0 := by
  obtain ⟨p,u,hm⟩ : ∃ p u : C(Ω,ℝ), ∀ η ξ, μ (fderiv ℝ (F ξ).n (jet A x)
      (0,l.smulRight ((F η).n (jet A x)))) = p η * u ξ := by
    cases isEmpty_or_nonempty Ω with
    | inl hΩ => exact ⟨0,0,fun η => isEmptyElim η⟩
    | inr hΩ =>
      obtain ⟨ξ₀⟩ := hΩ
      exact ⟨_,_,Signed.normal_factor H ha.2 ξ₀ l μ⟩
  have hw (ξ : Ω) : μ ((jet A x).2 ((F ξ).up (jet A x) l)) = (p*u) ξ := by
    rw [ContinuousMap.mul_apply,← hm,Sample.Binary.mixed_normal (ha.2 ξ)]
    change μ ((jet A x).2 ((F ξ).up (jet A x) l)) =
      μ ((jet A x).2 (Cone.timeForm (F ξ) (jet A x) ((F ξ).n (jet A x)) •
        (F ξ).up (jet A x) l))
    rw [Cone.timeForm_normal (ha.2 ξ),one_smul]
  rw [α.bracket H hU ha hp h1 hP hm hw,hz l μ p u _ hm hw,sub_self,
    ContinuousLinearMap.zero_apply,smul_zero]


/-- Exactness can be tested at one slice and one arbitrary spatial point. -/
theorem Marks.at_iff (r : Marks U F D h) (c : ClassData U F) (H : SmoothFamily F)
    (hh : h ≠ 0) (hA : A ∈ U) (x : X) :
    (∀ l μ v, (r.acts x l).test A μ v = 0) ↔ LawAt F (D (A x)) (jet A x) := by
  have ha : FitsAt F x A :=
    ⟨.of_forall fun _ => (c.smooth A hA).contDiffAt,c.common _ hA x⟩
  constructor
  · intro he
    refine Events.lawAt H hA ha hh (fun l => ?_)
    have p := r.pulse x l
    exact ⟨_,_,_,_,_,_,_,p,c.varied _ hA _ p.plateau (r.repeats x l).1,
      c.varied _ hA _ p.smooth (r.repeats x l).2,r.acts x l,he l⟩
  intro hz l
  have p := r.pulse x l
  exact test_of_lawAt hz H hA ha (r.acts x l) p
    (c.varied _ hA _ p.plateau (r.repeats x l).1)
    (c.varied _ hA _ p.smooth (r.repeats x l).2)

theorem Marks.lawAt (r : Marks U F D h) (c : ClassData U F) (H : SmoothFamily F)
    (hh : h ≠ 0) (he : r.Exact) (hA : A ∈ U) (x : X) :
    LawAt F (D (A x)) (jet A x) :=
  (r.at_iff c H hh hA x).mp (he A hA x)

theorem Marks.exact_iff (r : Marks U F D h) (c : ClassData U F) (H : SmoothFamily F)
    (hh : h ≠ 0) :
    r.Exact ↔ ∀ A ∈ U, ∀ x, LawAt F (D (A x)) (jet A x) :=
  ⟨fun he _ hA x => r.lawAt c H hh he hA x,
   fun hL A hA x => (r.at_iff c H hh hA x).mpr (hL A hA x)⟩

#print axioms Acts.bracket
#print axioms Acts.test_zero_iff
#print axioms lawAt
#print axioms test_of_lawAt
#print axioms Marks.at_iff
#print axioms Marks.lawAt
#print axioms Marks.exact_iff

end ADM.Slice.Events
