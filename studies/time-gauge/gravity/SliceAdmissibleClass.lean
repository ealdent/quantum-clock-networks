import SliceAdmissibleSharp

/-! # Admissible surface classes with periodic two-site actions -/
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

/-- Common geometric inputs, independent of the choice of generators. -/
structure ClassData (U : Set Surface) (F : Ω → Frame) : Prop where
  smooth : ∀ A ∈ U, ContDiff ℝ ∞ A
  common : ∀ A ∈ U, ∀ x, jet A x ∈ Multi.common F
  varied : ∀ A ∈ U, ∀ P, ContDiff ℝ ∞ P → periodic P → Stays U F A P
  reach : ∀ A ∈ U, Reach U (jet A 0)

def Paired (U : Set Surface) (F : Ω → Frame) (D : Readout Ω E) (h : ℝ) : Prop :=
  ∀ y, SlopeSeparated 0 y →
    ∃ (P Q : X → ℝ) (𝒟 : Submodule ℂ (Surface → E)) (K L : Module.End ℂ ↥𝒟),
      Pulses P Q 0 y ∧ periodic P ∧ periodic Q ∧ Closure U F D h 0 y P Q 𝒟 K L

variable (c : ClassData U F)
include c

omit [TopologicalSpace Ω] [CompactSpace Ω] in
theorem ClassData.at_zero (hA : A ∈ U) : Admissible F A :=
  ⟨fun _ _ => Eventually.of_forall fun _ => (c.smooth A hA).contDiffAt, c.common A hA 0⟩

omit [TopologicalSpace Ω] [CompactSpace Ω] in
theorem ClassData.constant (hA : A ∈ U) : Stays U F A 1 :=
  c.varied _ hA 1 contDiff_const (fun _ _ => rfl)

theorem ClassData.paired (H : SmoothFamily F) (hh : h ≠ 0) (hp : Paired U F D h) :
    PairAt U F D := by
  intro A hA y hy μ ν
  obtain ⟨P,Q,𝒟,K,L,p,hP,hQ,a⟩ := hp y hy
  have hg (x : X) : FitsAt F x A :=
    ⟨Eventually.of_forall fun _ => (c.smooth A hA).contDiffAt,c.common _ hA x⟩
  exact a.commute_at H p hA ⟨hg 0,hg y⟩ (c.varied _ hA _ p.smooth₁ hP)
    (c.varied _ hA _ p.smooth₂ hQ) hh μ ν

theorem ClassData.classify (H : SmoothFamily F) (ξ₀ : Ω) (hh : h ≠ 0)
    (hp : Paired U F D h) : OnSite U F D ↔ Sharp U F D :=
  sharp_iff H ξ₀ (fun A hA => c.common A hA 0) c.reach (c.paired H hh hp)
#print axioms ClassData.at_zero
#print axioms ClassData.constant
#print axioms ClassData.paired
#print axioms ClassData.classify

end LocalAction

end ADM.Slice
