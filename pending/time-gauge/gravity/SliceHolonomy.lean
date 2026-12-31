import SliceHolonomyBound

/-! # Intrinsic geometric readings and the obstruction to a common reference -/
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
open LocalAction.Torus (EU Periodic Deck)
open Events (SharpAt LocalAt)
variable {δ : Deck}

/-- No assumption on loop commutators. Sharpness and separated commutation
hold on every admissible embedded lift, even for different pulse domains. -/
theorem Marks.intrinsic (r : Marks T (EU F δ) F M h) (H : SmoothFamily F)
    (hper : Periodic F δ) (hc : T.Coherent (EU F δ) M)
    (ξ₀ : Ω) (hh : h ≠ 0) (rp : Paired T (EU F δ) F M h)
    (hj : r.Central) (he : r.Exact) (ha : A ∈ EU F δ) :
    (∀ x, SharpAt (M A x) F (jet A x)) ∧
      ∀ x y, SlopeSeparated x y → ∀ {f g : C(Ω,ℝ)},
        LocalAt F (jet A x) f → LocalAt F (jet A y) g →
          Commute ((M A x).avg f) ((M A y).avg g) :=
  ⟨r.sharp_at H hper hc ξ₀ hh rp hj he ha,
    fun _ _ hxy _ _ hf hg => r.separated H hper hc ξ₀ hh rp hj he ha hxy hf hg⟩

/-- Under the exact marked equations the centralizer requirement is also
necessary for all the intrinsic readings to be sharp. -/
theorem Marks.central_iff (r : Marks T (EU F δ) F M h) (H : SmoothFamily F)
    (hper : Periodic F δ) (hc : T.Coherent (EU F δ) M)
    (ξ₀ : Ω) (hh : h ≠ 0) (rp : Paired T (EU F δ) F M h) (he : r.Exact) :
    r.Central ↔ ∀ A ∈ EU F δ, ∀ x, SharpAt (M A x) F (jet A x) := by
  refine ⟨fun hj => (r.exact_iff_sharp H hper hc ξ₀ hh rp hj).mp he,?_⟩
  intro hs
  have c := EU.data H hper
  exact (r.exact_iff_central c H hc hh (fun A ha x =>
    (hs _ ha x).mark_law (c.common A ha x))).mp he

#print axioms Marks.intrinsic
#print axioms Marks.central_iff
#print axioms Transport.Coherent.represents_iff
#print axioms ViaCone.anchored
#print axioms ViaCone.loop_bound
#print axioms ViaCone.loop_bound_symm
end ADM.Slice.Holonomy
