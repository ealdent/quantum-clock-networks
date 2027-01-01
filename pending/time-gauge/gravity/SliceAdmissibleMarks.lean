import SliceAdmissibleClass

/-! # Exact classification on an admissible class -/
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

/-- The domain and all three operators may depend on the tested lapse. -/
structure Marks (U : Set Surface) (F : Ω → Frame) (D : Readout Ω E) (h : ℝ) where
  P : Cov → X → ℝ
  pulse : ∀ l, Pulse (P l) l
  repeats : ∀ l, periodic (P l)
  correction : Cov → Surface → Op E
  domain : Cov → Submodule ℂ (Surface → E)
  unit : ∀ l, Module.End ℂ ↥(domain l)
  normal : ∀ l, Module.End ℂ ↥(domain l)
  shift : ∀ l, Module.End ℂ ↥(domain l)
  acts : ∀ l, Acts U F D (P l) h (correction l) (domain l) (unit l) (normal l) (shift l)

variable (r : Marks U F D h)

def Marks.Exact : Prop :=
  ∀ A ∈ U, ∀ l μ v, (r.acts l).test A μ v = 0

theorem Marks.onSite (c : ClassData U F) (H : SmoothFamily F) (hh : h ≠ 0) :
    r.Exact ↔ OnSite U F D := by
  constructor
  · intro ht A hA
    refine lawAt H hA (c.at_zero hA) hh (c.constant hA) ?_
    intro l
    exact ⟨_,_,_,_,_,_,r.pulse l,c.varied _ hA _ (r.pulse l).smooth (r.repeats l),
      r.acts l,ht A hA l⟩
  · intro ht A hA l μ v
    exact (ht A hA).test H hA (c.at_zero hA) (r.acts l) (r.pulse l) (c.constant hA)
      (c.varied _ hA _ (r.pulse l).smooth (r.repeats l)) μ v

theorem Marks.classify (c : ClassData U F) (H : SmoothFamily F) (ξ₀ : Ω) (hh : h ≠ 0)
    (hp : Paired U F D h) : r.Exact ↔ Sharp U F D :=
  (r.onSite c H hh).trans (c.classify H ξ₀ hh hp)
#print axioms Marks.onSite
#print axioms Marks.classify

end LocalAction

end ADM.Slice
