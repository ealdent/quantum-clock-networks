import SliceTrivializeMount

/-! # Marked tests survive arbitrary unitary changes of representation -/
noncomputable section
namespace ADM.Slice.Trivialize
open Pair Filter Set
open ContinuousMeter (Readout N SmoothFamily Along)
open Endpoint.TwoSite (FitsAt Fits Pulses periodic probe)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 1800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A G : Surface} {U : Set Surface}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟}
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [CompleteSpace E]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E} {h : ℝ}
  {x y : X} {P Q : X → ℝ} {l : Cov} {B : Surface → Op E} {k : ℂ}

namespace Transport
variable (T : Transport E) {D : V → Readout Ω E}
  (r : Events.Marks U F D h)

def mount_marks : Marks T U F (T.mount D) h where
  Q := r.Q
  P := r.P
  pulse := r.pulse
  repeats := r.repeats
  correction x l A := T.out.back A (r.correction x l A)
  domain x l := T.out.space (r.domain x l)
  unit x l := T.out.gen (r.unit x l)
  normal x l := T.out.gen (r.normal x l)
  shift x l := T.out.gen (r.shift x l)
  marks x l a μ v := by
    refine ⟨_,(r.acts x l).probe a μ v,?_⟩
    funext G
    change T.out.move 0 G (Events.mark x a μ v G) = mark T x a μ v G
    rw [out_forward,Events.mark,mark,← Complex.coe_smul,map_smul,Complex.coe_smul]
  unit_rule x l := T.mount_rule (r.acts x l).unit
  normal_rule x l := T.mount_principal (r.acts x l).pulse
  shift_rule x l := T.mount_principal (r.acts x l).raised

theorem mount_affine (x : X) (l : Cov) (a : V) (μ : V →L[ℝ] ℝ) (v : E) :
    (T.mount_marks r).affine x l a μ v =
      T.out.coord (r.domain x l) ((r.acts x l).center a μ v) := by
  refine Subtype.ext (funext fun G => ?_)
  change mark T x a μ v G = (T.out.coord _ ((r.acts x l).center a μ v)).val G
  rw [T.out_coord]
  change mark T x a μ v G = T.move G 0 (Events.mark x a μ v G)
  rw [mark,Events.mark,← Complex.coe_smul,← Complex.coe_smul,map_smul]

theorem mount_test (A : Surface) (x : X) (l : Cov) (μ : V →L[ℝ] ℝ) (v : E) :
    (T.mount_marks r).test A x l μ v = (r.acts x l).test A μ v := by
  change T.move 0 A (((T.mount_marks r).defect x l
    ((T.mount_marks r).affine x l (A x) μ v)).val A) = _
  rw [mount_affine]
  change T.move 0 A (((T.out.gen (r.unit x l) * T.out.gen (r.normal x l)
    - T.out.gen (r.normal x l) * T.out.gen (r.unit x l) - T.out.gen (r.shift x l))
    (T.out.coord _ ((r.acts x l).center _ _ _))).val A) = _
  rw [← T.out.defect,T.out.gen_coord,T.out_coord,T.undo]
  rfl

theorem mount_diagonal_iff : (T.mount_marks r).Diagonal ↔ r.Exact := by
  rw [(T.mount_marks r).diagonal_iff_exact (T.mount_coherent U D)]
  unfold Events.Marks.Exact
  simp only [Marks.fixed_test,T.mount_test]

/-- This also proves that the weaker, direct matrix-element hypotheses
on the original outputs survive a round trip, without ZeroRegular. -/
theorem mount_unit (x : X) (l : Cov) (a : V) (μ : V →L[ℝ] ℝ) (v : E) (A : Surface) :
    let r' := (T.mount_marks r).fixed (T.mount_coherent U D)
    (r'.unit x l ((r'.acts x l).center a μ v)).val A =
      (r.unit x l ((r.acts x l).center a μ v)).val A := by
  dsimp only
  rw [Marks.fixed_center,mount_affine]
  change (T.gen (T.out.gen (r.unit x l)) (T.coord _
    (T.out.coord _ ((r.acts x l).center a μ v)))).val A = _
  rw [T.gen_coord,T.out.gen_coord,T.coord_apply,T.out_coord,T.undo]

theorem mount_weak_iff :
    ((T.mount_marks r).fixed (T.mount_coherent U D)).Weak ↔ r.Weak := by
  unfold Events.Marks.Weak
  simp only [T.mount_unit]

#print axioms mount_marks
#print axioms mount_test
#print axioms mount_diagonal_iff
#print axioms mount_weak_iff
end Transport
end ADM.Slice.Trivialize
