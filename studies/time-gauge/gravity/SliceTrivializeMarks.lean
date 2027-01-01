import SliceTrivializeRule

/-! # Transported affine probes and the exact bracket test -/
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
variable {T : Transport E}

/-- A marked affine evaluation with a parallel coefficient. -/
def mark (T : Transport E) (x : X) (a : V) (μ : V →L[ℝ] ℝ) (v : E) (G : Surface) : E :=
  μ (G x - a) • T.move G 0 v

omit [CompleteSpace E] in
theorem pull_mark (T : Transport E) (x : X) (a : V) (μ : V →L[ℝ] ℝ) (v : E) :
    T.pull (mark T x a μ v) = Events.mark x a μ v := by
  funext G
  change T.move 0 G (μ (G x - a) • T.move G 0 v) = μ (G x - a) • v
  rw [← Complex.coe_smul,map_smul,T.undo,Complex.coe_smul]

/-- Generators act in the given, potentially discontinuous, representation.
Only the plateau generator needs a zeroth-order correction. -/
structure Marks (T : Transport E) (U : Set Surface) (F : Ω → Frame)
    (M : Surface → X → Readout Ω E) (h : ℝ) where
  Q : X → Cov → X → ℝ
  P : X → Cov → X → ℝ
  pulse : ∀ x l, Events.Pulse x (Q x l) (P x l) l
  repeats : ∀ x l, periodic (Q x l) ∧ periodic (P x l)
  correction : X → Cov → Surface → Op E
  domain : X → Cov → Submodule ℂ (Surface → E)
  unit : ∀ x l, Module.End ℂ ↥(domain x l)
  normal : ∀ x l, Module.End ℂ ↥(domain x l)
  shift : ∀ x l, Module.End ℂ ↥(domain x l)
  marks : ∀ x l a μ v, mark T x a μ v ∈ domain x l
  unit_rule : ∀ x l, Action T U M x (FitsAt F x)
    (fun A ξ => deform (F ξ) (Q x l) 0 A) (-Complex.I * (h:ℂ)) (correction x l) (unit x l)
  normal_rule : ∀ x l, Action T U M x (FitsAt F x)
    (fun A ξ => deform (F ξ) (P x l) 0 A) (-Complex.I * (h:ℂ)) 0 (normal x l)
  shift_rule : ∀ x l, Action T U M x (FitsAt F x)
    (fun A ξ => compose (F ξ) (Q x l) 0 (P x l) 0 A) ((h:ℂ)^2) 0 (shift x l)

namespace Marks
variable (r : Marks T U F M h)

/-- The fixed-coordinate actions required by the event classification. -/
def fixed (hc : T.Coherent U M) : Events.Marks U F (T.event U M) h where
  Q := r.Q
  P := r.P
  pulse := r.pulse
  repeats := r.repeats
  correction x l A := T.back A (r.correction x l A)
  domain x l := T.space (r.domain x l)
  unit x l := T.gen (r.unit x l)
  normal x l := T.gen (r.normal x l)
  shift x l := T.gen (r.shift x l)
  acts x l := {
    probe := fun a μ v => ⟨_,r.marks x l a μ v,pull_mark T x a μ v⟩
    unit := (r.unit_rule x l).read hc
    pulse := (r.normal_rule x l).principal hc
    raised := (r.shift_rule x l).principal hc }

def affine (x : X) (l : Cov) (a : V) (μ : V →L[ℝ] ℝ) : E →ₗ[ℂ] ↥(r.domain x l) where
  toFun v := ⟨_,r.marks x l a μ v⟩
  map_add' v w := by
    refine Subtype.ext (funext fun G => ?_)
    change mark T x a μ (v+w) G = mark T x a μ v G + mark T x a μ w G
    rw [mark,mark,mark,map_add,smul_add]
  map_smul' c v := by
    refine Subtype.ext (funext fun G => ?_)
    change mark T x a μ (c • v) G = c • mark T x a μ v G
    rw [mark,mark,map_smul,smul_comm]

theorem fixed_center (hc : T.Coherent U M) (x : X) (l : Cov) (a : V)
    (μ : V →L[ℝ] ℝ) (v : E) :
    ((r.fixed hc).acts x l).center a μ v =
      T.coord (r.domain x l) (r.affine x l a μ v) :=
  Subtype.ext (pull_mark T x a μ v).symm

def defect (x : X) (l : Cov) : Module.End ℂ ↥(r.domain x l) :=
  r.unit x l * r.normal x l - r.normal x l * r.unit x l - r.shift x l

/-- Evaluate the bracket of the given generators, before fixing coordinates.
The output is brought back to the fiber used to specify the probe. -/
def test (A : Surface) (x : X) (l : Cov) (μ : V →L[ℝ] ℝ) : Module.End ℂ E where
  toFun v := T.move 0 A ((r.defect x l (r.affine x l (A x) μ v)).val A)
  map_add' v w := by simp only [map_add,Submodule.coe_add,Pi.add_apply]
  map_smul' c v := by simp only [map_smul,Submodule.coe_smul,Pi.smul_apply,RingHom.id_apply]

theorem fixed_test (hc : T.Coherent U M) (A : Surface) (x : X) (l : Cov)
    (μ : V →L[ℝ] ℝ) (v : E) :
    ((r.fixed hc).acts x l).test A μ v = r.test A x l μ v := by
  rw [Events.Acts.test,r.fixed_center]
  change ((T.gen (r.unit x l) * T.gen (r.normal x l) -
    T.gen (r.normal x l) * T.gen (r.unit x l) - T.gen (r.shift x l))
    (T.coord (r.domain x l) (r.affine x l (A x) μ v))).val A = _
  rw [← T.defect,T.gen_coord]
  rfl

/-- Scalar tests only. Both vectors are represented at the same surface A.
The complex diagonal is used, including its imaginary part. -/
def Diagonal : Prop :=
  ∀ A ∈ U, ∀ x l μ (v : E),
    ⟪(r.defect x l (r.affine x l (A x) μ v)).val A,T.move A 0 v⟫_ℂ = 0

theorem diagonal_iff_exact (hc : T.Coherent U M) :
    r.Diagonal ↔ (r.fixed hc).Exact := by
  have hs (A : Surface) (x : X) (l : Cov) (μ : V →L[ℝ] ℝ) (v : E) :
      ⟪(r.defect x l (r.affine x l (A x) μ v)).val A,T.move A 0 v⟫_ℂ =
        ⟪r.test A x l μ v,v⟫_ℂ := by
    rw [← (T.move 0 A).inner_map_map _ (T.move A 0 v),T.undo]; rfl
  constructor
  · intro hd A hA x l μ v
    have hz : r.test A x l μ = 0 := by
      apply (inner_map_self_eq_zero _).mp
      intro w
      rw [← hs]
      exact hd A hA x l μ w
    rw [r.fixed_test,hz,LinearMap.zero_apply]
  · intro he A hA x l μ v
    rw [hs,← r.fixed_test hc,he A hA,inner_zero_left]

/-- It suffices that the defect depend only on the section value there.
An arbitrary zeroth-order anomaly is invisible to these tests. -/
theorem diagonal_of_local
    (he : ∀ A ∈ U, ∀ x l, ∀ Ψ : ↥(r.domain x l),
      Ψ.val A = 0 → (r.defect x l Ψ).val A = 0) : r.Diagonal := by
  intro A hA x l μ v
  rw [he A hA,inner_zero_left]
  change mark T x (A x) μ v A = 0
  simp [mark]

#print axioms fixed
#print axioms fixed_test
#print axioms diagonal_iff_exact
#print axioms diagonal_of_local
end Marks
end ADM.Slice.Trivialize
