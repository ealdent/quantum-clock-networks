import SliceEventsActionOne

/-! # Isolating the normal readout from the action on affine marks -/
noncomputable section
namespace ADM.Slice.Events
open Pair Filter Set
open ContinuousMeter (Readout N SmoothFamily)
open Endpoint.TwoSite (FitsAt periodic)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1400000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {F : Ω → Frame} {D : V → Readout Ω E}
  {x : X} {P Q : X → ℝ} {A : Surface} {U : Set Surface}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟} {h : ℝ}
  {l : Cov} {B : Surface → Op E}

variable (α : Acts U F D x Q P h B 𝒟 K L R)

/-- Differences of permitted affine marks supply all constant sections. -/
def Acts.constant (v : E) : ↥𝒟 :=
  α.center 0 (ContinuousLinearMap.fst ℝ ℝ X) v -
    α.center (1,0) (ContinuousLinearMap.fst ℝ ℝ X) v

theorem Acts.constant_apply (v : E) (A : Surface) :
    (α.constant v).val A = v := by
  change mark x 0 (ContinuousLinearMap.fst ℝ ℝ X) v A -
    mark x (1,0) (ContinuousLinearMap.fst ℝ ℝ X) v A = v
  unfold mark
  rw [← sub_smul]
  simp

theorem Acts.move_center (a : V) (μ : V →L[ℝ] ℝ) (v : E) :
    α.center a μ v = α.center 0 μ v - (μ a : ℂ) • α.constant v := by
  refine Subtype.ext (funext fun A => ?_)
  change mark x a μ v A = mark x 0 μ v A - (μ a : ℂ) • (α.constant v).val A
  rw [α.constant_apply,Complex.coe_smul]
  simp [mark,sub_smul]

/-- The coefficient of the constant output changes with the event. This is
an evaluation identity, not multiplication of a section inside the domain. -/
theorem Acts.read_inner (H : SmoothFamily F) (hU : A ∈ U) (ha : FitsAt F x A)
    (hp : Pulse x Q P l) (hh : h ≠ 0) (μ : V →L[ℝ] ℝ) (v w : E) :
    ⟪w,(D (A x)).avg (N F μ (jet A x)) v⟫_ℂ =
      (-Complex.I * (h:ℂ))⁻¹ * (⟪w,(K (α.center 0 μ v)).val A⟫_ℂ -
        (μ (A x) : ℂ) * ⟪w,(K (α.constant v)).val A⟫_ℂ) := by
  have hk : -Complex.I * (h:ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hh)
  have he := α.unit_mark H hU ha hp rfl μ v
  rw [α.move_center,map_sub,map_smul] at he
  change (K (α.center 0 μ v)).val A - (μ (A x) : ℂ) • (K (α.constant v)).val A = _ at he
  have hi := congrArg (fun z : E => ⟪w,z⟫_ℂ) he
  simp only [inner_sub_right,inner_smul_right] at hi
  rw [hi,← mul_assoc,inv_mul_cancel₀ hk,one_mul]

/-- Weak regularity is only tested on the plateau operator at covector zero.
In particular no continuity is postulated for D or the correction. -/
def Marks.Weak (r : Marks U F D h) : Prop :=
  ∀ A ∈ U, ∀ (x : X) (a : V) (μ : V →L[ℝ] ℝ) (v w : E),
    ContinuousAt (fun d : V =>
      ⟪w,(r.unit x 0 ((r.acts x 0).center a μ v)).val (fun y => A y + d)⟫_ℂ) 0

#print axioms Acts.constant_apply
#print axioms Acts.move_center
#print axioms Acts.read_inner
#print axioms Marks.Weak
end ADM.Slice.Events
