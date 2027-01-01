import SliceAdmissibleRealizePair
import SliceBinaryCell

/-! # A compact double cover with arbitrary smooth normals in either orientation -/
noncomputable section
namespace ADM.Slice.LocalAction.Realize

open Filter Set Pair MeasureTheory Direct
open ContinuousMeter (Readout Admissible Along SmoothFamily)
open ContinuousMeter.Realization.Integral
open Sample.Binary (site)
open Endpoint.TwoSite (Pulses probe periodic)
open scoped Topology ContDiff Classical
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

namespace Both
open Shift (H)
open scoped InnerProductSpace


variable {b : Bundle} {A : Surface} {S : Finset X}

/-- Flipping only the normal preserves the frame axioms and the jet patch. -/
def opposite (f : Frame) : Frame where
  dom := f.dom
  isOpen := f.isOpen
  g := f.g
  n := -f.n
  up := f.up
  smooth := f.smooth.neg
  smoothUp := f.smoothUp
  sym := f.sym
  unit z hz := by simpa using f.unit z hz
  orth z hz x := by simpa using congrArg Neg.neg (f.orth z hz x)
  pos := f.pos
  raise := f.raise

abbrev Label (b : Bundle) := Bool × Band b

def geometry (b : Bundle) (ξ : Label b) : Frame :=
  if ξ.1 then frames b ξ.2 else opposite (frames b ξ.2)

theorem patch_iff (z : Jet) :
    z ∈ Multi.common (geometry b) ↔ z ∈ Multi.common (frames b) := by
  constructor
  · exact fun hz ξ => hz (true,ξ)
  · rintro hz ⟨k,ξ⟩
    cases k <;> exact hz ξ

theorem smooth_geometry (b : Bundle) : SmoothFamily (geometry b) := by
  have he : Multi.common (geometry b) = Multi.common (frames b) :=
    Set.ext patch_iff
  let I : Label b × Jet → Band b × Jet := fun x => (x.1.2,x.2)
  let σ : Label b × Jet → ℝ := fun x => if x.1.1 then 1 else -1
  have hi : Continuous I := continuous_fst.snd.prodMk continuous_snd
  have hs : Continuous σ :=
    (continuous_of_discreteTopology (f:=fun i : Bool => if i then (1:ℝ) else -1)).comp
      continuous_fst.fst
  have hm : MapsTo I (univ ×ˢ Multi.common (geometry b))
      (univ ×ˢ Multi.common (frames b)) := fun _ hh => ⟨mem_univ _,(patch_iff _).mp hh.2⟩
  refine ⟨he.symm ▸ (smooth b).open_common,?_,?_⟩
  · refine (hs.continuousOn.smul ((smooth b).normal.comp hi.continuousOn hm)).congr ?_
    rintro ⟨⟨i,ξ⟩,z⟩ _
    cases i <;> simp [geometry,opposite,σ,I]
  · refine (hs.continuousOn.smul ((smooth b).derivative.comp hi.continuousOn hm)).congr ?_
    rintro ⟨⟨i,ξ⟩,z⟩ _
    cases i <;> simp [geometry,opposite,σ,I,fderiv_neg]
    exact (neg_one_smul ℝ (fderiv ℝ (frames b ξ).n z)).symm

theorem neg_deform (ξ : Band b) (P : X → ℝ) (A : Surface) :
    deform (geometry b (false,ξ)) P 0 A = -deform (frames b ξ) P 0 A := by
  ext1 x
  simp [geometry,opposite,deform]

theorem same_raised (ξ : Band b) (P Q : X → ℝ) (A : Surface) :
    compose (geometry b (false,ξ)) P 0 Q 0 A = compose (frames b ξ) P 0 Q 0 A := by
  ext1 x
  simp [geometry,opposite,compose,deform,lapseBracket,shiftBracket]

/-- The orientation changes between the two halves of the history axis. -/
def sign : Op Shift.H := BinaryCell.P - (1 - BinaryCell.P)

theorem sign_sq : sign * sign = 1 := by
  have hp := BinaryCell.gate.idem
  unfold sign
  simp only [mul_sub,sub_mul,mul_one,one_mul,hp]
  abel

theorem sign_ae (ψ : H) :
    ⇑(sign ψ) =ᵐ[volume] fun r => (if r ≤ 0 then (1:ℂ) else -1) * ψ r := by
  unfold sign
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]
  filter_upwards [BinaryCell.gate.acts ψ,Lp.coeFn_sub (BinaryCell.P ψ) (ψ - BinaryCell.P ψ),
    Lp.coeFn_sub ψ (BinaryCell.P ψ)] with r hp h₁ h₂
  rw [h₁,Pi.sub_apply,h₂,Pi.sub_apply,hp]
  by_cases h : r ≤ 0 <;> simp [h]

theorem sign_observable (b : Bundle) (S : Finset X) : Observable b S sign :=
  observable_of_ae b S sign_ae

/-- Orientation acts on the genuine invariant core. -/
def grade (b : Bundle) (S : Finset X) : Module.End ℂ ↥(full b S) :=
  pointAction sign (sign_observable b S).preserves

theorem grade_sq (b : Bundle) (S : Finset X) : grade b S * grade b S = 1 := by
  refine LinearMap.ext fun Ψ => Subtype.ext (funext fun A => ?_)
  change (sign * sign) (Ψ.val A) = Ψ.val A
  rw [sign_sq,ContinuousLinearMap.one_apply]

theorem grade_commute (b : Bundle) (h : ℝ) {P : X → ℝ} (hp : Regular S ℝ P) :
    Commute (grade b S) (Direct.gen b h hp (regular_zero S)) :=
  (sign_observable b S).central _

#print axioms opposite
#print axioms smooth_geometry
#print axioms same_raised
#print axioms sign_observable
#print axioms grade_sq
#print axioms grade_commute

end Both
end ADM.Slice.LocalAction.Realize
