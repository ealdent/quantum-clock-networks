import SliceHolonomyProduct
import SliceTrivializePairs

/-! # Separated-site gates on one admitted surface -/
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

/-- Product probes form the entire required domain content. No common
domain for different site pairs is imposed. -/
structure PairTest (T : Transport E) (U : Set Surface) (F : Ω → Frame)
    (M : Surface → X → Readout Ω E) (h : ℝ) (x y : X) where
  P : X → ℝ
  Q : X → ℝ
  pulse : Pulses P Q x y
  repeats : periodic P ∧ periodic Q
  domain : Submodule ℂ (Surface → E)
  K : Module.End ℂ ↥domain
  L : Module.End ℂ ↥domain
  products : ∀ A ∈ U, ∀ μ ν v, product T A x y μ ν v ∈ domain
  first : Principal T U M x (fun A ξ => deform (F ξ) P 0 A) (-Complex.I * (h:ℂ)) K
  second : Principal T U M y (fun A ξ => deform (F ξ) Q 0 A) (-Complex.I * (h:ℂ)) L

namespace PairTest
variable (r : PairTest T U F M h x y)

def Closed : Prop :=
  ∀ A, ∀ ha : A ∈ U, ∀ μ ν v, ((r.K*r.L-r.L*r.K) ⟨_,r.products A ha μ ν v⟩).val A = 0

/-- An ordinary first-order commutator implies the required tests for any
choice of T, even a discontinuous one. -/
theorem closed_of_flat (c : ClassData U F) (hf : LocalAction.Flat U F x y (r.K*r.L-r.L*r.K)) :
    r.Closed := by
  intro A ha μ ν v
  have fit (x : X) : FitsAt F x A :=
    ⟨.of_forall fun _ => (c.smooth _ ha).contDiffAt,c.common _ ha x⟩
  apply hf _ _ ha ⟨fit x,fit y⟩
  · change product T A x y μ ν v A = 0
    simp [product]
  · intro Z
    have hd := Trivialize.flat_curve (fun t => T.move (line A Z t) A)
      (by simp [Endpoint.TwoSite.probe]) (Endpoint.TwoSite.probe_flat A Z x y μ ν v)
    simpa only [Endpoint.TwoSite.probe,smul_move] using hd

theorem commute_at (c : ClassData U F) (H : SmoothFamily F) (hc : T.Coherent U M)
    (m : Marks T U F M h) (hh : h ≠ 0) (hr : r.Closed) (ha : A ∈ U) (μ ν : V →L[ℝ] ℝ) :
    Commute ((M A x).avg (N F μ (jet A x))) ((M A y).avg (N F ν (jet A y))) := by
  change _ * _ = _ * _
  ext v
  let Ψ : ↥r.domain := ⟨_,r.products A ha μ ν v⟩
  have hv : Ψ.val = product T A x y μ ν v := rfl
  have hv' := hv.trans (product_swap T A x y μ ν v)
  have he := hr _ ha μ ν v
  change (r.K (r.L Ψ)).val A - (r.L (r.K Ψ)).val A = 0 at he
  have g := (m.atSite x 0).radial
  rw [ordered c H g hc ha r.pulse r.repeats.1 r.repeats.2 r.first r.second hv,
    ordered c H g hc ha r.pulse.swap r.repeats.2 r.repeats.1 r.second r.first hv',
    ← smul_sub] at he
  have hk := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hh)
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (mul_ne_zero hk hk))

end PairTest

def Paired (T : Transport E) (U : Set Surface) (F : Ω → Frame)
    (M : Surface → X → Readout Ω E) (h : ℝ) : Prop :=
  ∀ x y, SlopeSeparated x y → ∃ r : PairTest T U F M h x y, r.Closed

theorem Paired.commute_at (rp : Paired T U F M h) (c : ClassData U F) (H : SmoothFamily F)
    (hc : T.Coherent U M) (m : Marks T U F M h) (hh : h ≠ 0)
    (ha : A ∈ U) (hxy : SlopeSeparated x y) (μ ν : V →L[ℝ] ℝ) :
    Commute ((M A x).avg (N F μ (jet A x))) ((M A y).avg (N F ν (jet A y))) := by
  obtain ⟨r,hr⟩ := rp x y hxy
  exact r.commute_at c H hc m hh hr ha μ ν

#print axioms PairTest.closed_of_flat
#print axioms PairTest.commute_at
#print axioms Paired.commute_at
end ADM.Slice.Holonomy
