import SliceHolonomyMarks

/-! # Exact correction term for the local normal bracket -/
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

namespace Marked
variable (r : Marked T U F M h x l)

/-- The intrinsic zeroth-order response of the lapse vanishing at x.
Linearity suffices, even if unbounded in the surface parameters. -/
def vertical (ha : A ∈ U) : Module.End ℂ E where
  toFun v := (r.normal (r.radial.sectionAt ha v)).val A
  map_add' v w := by
    have hs : r.radial.sectionAt ha (v+w) =
        r.radial.sectionAt ha v + r.radial.sectionAt ha w := by
      refine Subtype.ext (funext fun G => ?_)
      exact map_add (T.move G A) v w
    rw [hs,map_add]; rfl
  map_smul' b v := by
    have hs : r.radial.sectionAt ha (b • v) = b • r.radial.sectionAt ha v := by
      refine Subtype.ext (funext fun G => ?_)
      exact map_smul (T.move G A) b v
    rw [hs,map_smul]; rfl

def Central : Prop :=
  ∀ A, ∀ ha : A ∈ U, ∀ μ : V →L[ℝ] ℝ,
    Commute ((M A x).avg (N F μ (jet A x))).toLinearMap (r.vertical ha)

theorem central_of_zero (hz : ∀ A, ∀ ha : A ∈ U, ∀ v,
    (r.normal (r.radial.sectionAt ha v)).val A = 0) : r.Central := by
  intro A ha μ
  have he : r.vertical ha = 0 := LinearMap.ext (hz A ha)
  rw [he]
  exact Commute.zero_right _

theorem first (c : ClassData U F) (H : SmoothFamily F)
    (ha : A ∈ U) (μ : V →L[ℝ] ℝ) (v : E) :
    (r.unit (r.normal (r.center ha μ v))).val A =
      (-Complex.I * (h:ℂ)) • (M A x).avg (N F μ (jet A x)) (r.vertical ha v) := by
  apply r.unit_rule _ _ ha (by simp [r.normal_mark c ha ha])
  intro ξ
  let Z := deform (F ξ) r.Q 0 A
  have hs := c.varied _ ha _ r.pulse.plateau r.repeats.1 ξ
  have ht := r.radial.along ha Z hs (r.normal (r.radial.sectionAt ha v))
  have hd := scaled_curve ((tendsto_const_nhds (x := N F μ (jet A x) ξ)).smul ht)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hs] with t hG
  rw [r.normal_mark c ha hG,smul_move,← mul_smul]
  have he : μ (line A Z t x - A x) = t * N F μ (jet A x) ξ := by
    rw [H.N_apply _ (c.common _ ha x)]
    simp [Z,line_apply,deform,r.pulse.one.self_of_nhds]
  rw [he]

/-- The event x is held fixed throughout the zero-site pulse. Its readout
returns to the base fiber exactly, without differentiating transport. -/
theorem cross (c : ClassData U F) (H : SmoothFamily F) (hc : T.Coherent U M)
    (ha : A ∈ U)
    (hm : ∀ η ξ, μ (fderiv ℝ (F ξ).n (jet A x)
      (0,l.smulRight ((F η).n (jet A x)))) = p η * u ξ) (v : E) (η : Ω) :
    let Y := line A (deform (F η) r.P 0 A)
    HasDerivAt (fun t => T.move A (Y t) ((r.unit (r.center ha μ v)).val (Y t)))
      (p η • ((-Complex.I * (h:ℂ)) • (M A x).avg u v)) 0 := by
  intro Y
  have hfit : FitsAt F x A := ⟨.of_forall fun _ => (c.smooth _ ha).contDiffAt,c.common _ ha x⟩
  have hs : ∀ ξ, (p η • u) ξ = μ (fderiv ℝ (F ξ).n (jet A x)
      (0,l.smulRight ((F η).n (jet A x)))) := fun ξ => (hm η ξ).symm
  have hd := H.deriv_N μ (r.pulse.line_deriv H hfit η) (by rw [line_zero]) hfit.2 hs
  have he := Readout.deriv_apply (D := M A x) hd v (-Complex.I * (h:ℂ))
  rw [map_smul,ContinuousLinearMap.smul_apply,smul_comm] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [c.varied _ ha _ r.pulse.smooth r.repeats.2 η] with t ht
  change Y t ∈ U at ht
  have hy : Y t x = A x := by simp [Y,line_apply,deform,r.pulse.zero]
  rw [r.unit_mark c H ha ht,hy,sub_self,map_zero,zero_smul,add_zero,map_smul,
    hc A ha (Y t) ht x x hy.symm,T.undo]

theorem second (c : ClassData U F) (H : SmoothFamily F) (hc : T.Coherent U M)
    (ha : A ∈ U)
    (hm : ∀ η ξ, μ (fderiv ℝ (F ξ).n (jet A x)
      (0,l.smulRight ((F η).n (jet A x)))) = p η * u ξ) (v : E) :
    (r.normal (r.unit (r.center ha μ v))).val A =
      (-(h:ℂ)^2) • (M A x).avg p ((M A x).avg u v) +
      (-Complex.I * (h:ℂ)) • r.vertical ha ((M A x).avg (N F μ (jet A x)) v) := by
  rw [r.normal_rule.full r.radial _ ha p _ (r.cross c H hc ha hm v),
    r.unit_mark c H ha ha,sub_self,map_zero,zero_smul,add_zero,T.refl,
    map_smul,smul_smul]
  have he : (-Complex.I * (h:ℂ)) * (-Complex.I * (h:ℂ)) = -(h:ℂ)^2 := by
    linear_combination (h:ℂ)^2 * Complex.I_sq
  rw [he,← map_smul (r.vertical ha)]
  rfl

def test (ha : A ∈ U) (μ : V →L[ℝ] ℝ) (v : E) : E :=
  ((r.unit*r.normal - r.normal*r.unit - r.shift) (r.center ha μ v)).val A

/-- With unrestricted radial corrections there is one additional
commutator, displayed here before any centralizer assumption. -/
theorem bracket (c : ClassData U F) (H : SmoothFamily F) (hc : T.Coherent U M)
    (ha : A ∈ U) {w : C(Ω,ℝ)}
    (hm : ∀ η ξ, μ (fderiv ℝ (F ξ).n (jet A x)
      (0,l.smulRight ((F η).n (jet A x)))) = p η * u ξ)
    (hw : ∀ ξ, μ ((jet A x).2 ((F ξ).up (jet A x) l)) = w ξ) (v : E) :
    r.test ha μ v =
      (h:ℂ)^2 • (((M A x).avg p * (M A x).avg u - (M A x).avg w) v) +
      (-Complex.I * (h:ℂ)) •
        ((M A x).avg (N F μ (jet A x)) (r.vertical ha v) -
          r.vertical ha ((M A x).avg (N F μ (jet A x)) v)) := by
  change (r.unit (r.normal (r.center ha μ v))).val A -
    (r.normal (r.unit (r.center ha μ v))).val A -
    (r.shift (r.center ha μ v)).val A = _
  rw [r.first c H ha,r.second c H hc ha hm,r.shift_mark ha hw]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,smul_sub,neg_smul]
  abel

#print axioms central_of_zero
#print axioms first
#print axioms second
#print axioms bracket
end Marked
end ADM.Slice.Holonomy
