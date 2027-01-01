import SliceAdmissibleLocal

/-! # Exact sharpness on all data accessible to the class of surfaces -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalAction
open ContinuousMeter Pair Endpoint.TwoSite
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : Ω → Frame} {D : Readout Ω E} {z : Jet}
  {U : Set Surface} {h : ℝ} {A : Surface}

/-- The equivalence relation uses only data at events hit by the class. -/
def Same (U : Set Surface) (F : Ω → Frame) (ξ η : Ω) : Prop :=
  ∀ A ∈ U, ((F ξ).g (A 0),(F ξ).n (jet A 0)) =
    ((F η).g (A 0),(F η).n (jet A 0))

def Sharp (U : Set Surface) (F : Ω → Frame) (D : Readout Ω E) : Prop :=
  ∀ f : C(Ω,ℝ), (∀ ξ η, Same U F ξ η → f ξ = f η) → f ∈ D.sharp

theorem Sharp.onSite (hs : Sharp U F D) (hg : ∀ A ∈ U, jet A 0 ∈ Multi.common F) :
    OnSite U F D := by
  intro A hA l μ X Y W hm hw
  have he : W = X*Y := by
    ext ξ
    rw [← hw,ContinuousMap.mul_apply,← hm,Sample.Binary.mixed_normal (hg A hA ξ)]
    change _ = μ ((jet A 0).2 (Cone.timeForm (F ξ) (jet A 0) ((F ξ).n (jet A 0)) • _))
    rw [Cone.timeForm_normal (hg A hA ξ),one_smul]
  rw [he]
  by_cases hy : ∀ ξ, Y ξ = 0
  · rw [show Y = 0 from ContinuousMap.ext hy]
    simp
  obtain ⟨u,hu⟩ := not_forall.mp hy
  apply Eq.symm
  apply D.mem_sharp.mp
  apply hs
  intro ξ η h
  apply mul_right_cancel₀ hu
  rw [← hm, ← hm, (Prod.mk.inj (h A hA)).2]

theorem sharp_iff (H : SmoothFamily F) (ξ₀ : Ω)
    (hg : ∀ A ∈ U, jet A 0 ∈ Multi.common F)
    (hr : ∀ A ∈ U, Reach U (jet A 0)) (hp : PairAt U F D) :
    OnSite U F D ↔ Sharp U F D := by
  refine ⟨?_,fun hs => hs.onSite hg⟩
  intro h f hf
  apply D.sharp_iff_indistinguishable.mpr
  intro ξ η he
  apply hf
  intro A hA
  have ht := (hr A hA).tests H (hg A hA) hp h ξ₀
  exact Signed.same_of_sixBands D H (hg A hA) ξ₀
    (Signed.bands_of_tests H (hg A hA) ξ₀ ht) he

theorem Sharp.separating (hs : Sharp U F D) (hi : ∀ ξ η, Same U F ξ η → ξ = η) :
    D.sharp = ⊤ :=
  top_unique (fun f _ => hs f fun _ _ e => congrArg f (hi _ _ e))
#print axioms Sharp.onSite
#print axioms sharp_iff
#print axioms Sharp.separating

end LocalAction

end ADM.Slice
