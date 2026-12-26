import Formal.RingJointInput
import Formal.RingReceiver

/-!
A complete measurement on the entire physical space. Each logical
outcome has its original Born weight. The extra outcome annihilates
the code subspace, including the antisymmetric constant word.
-/
noncomputable section
namespace RingJointLift
open Matrix RingJointInput RingGram RingRealize RingFrames RingStation
open RingImplementation RingForest RingFourier RingGraph RingRun RingHaar RingCosine
open scoped ComplexConjugate ComplexOrder MatrixOrder

variable {E L I : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (R : RingHaar.Ring E) (X : Links E L) (f : I → Finset E → ℂ)

def effect : Option I → Mat (Register E L)
  | none => gram (complement (code R X))
  | some i => gram (post (code R X) (pureBlock (f i)))

def report (U : I → Report E) : Option I → Report E
  | none => ⟨fun _ => 1,fun _ => norm_one⟩
  | some i => U i

theorem positive (i : Option I) : (effect R X f i).PosSemidef := by
  cases i <;> exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq E] in
theorem pure (i : I) : (pureBlock (f i)).PosSemidef := by
  rw [← bra_effect]
  exact posSemidef_conjTranspose_mul_self _

variable [Fintype I] {f}

theorem full (h : Frame f) : ∑ i, effect R X f i = 1 := by
  have d := RingRealize.complete (code R X) (pure f) (h.trans (isometry R X).symm)
  rw [Fintype.sum_option,add_comm]
  exact d.1

theorem recover (h : Frame f) (i : Option I) :
    pull (code R X) (entries (effect R X f i)) =
      entries (i.elim 0 fun j => pureBlock (f j)) := by
  have total := h.trans (isometry R X).symm
  cases i with
  | none =>
    rw [effect,pull_gram,(RingRealize.complete _ (pure f) total).2]
    simp [gram]
  | some i =>
    rw [effect,pull_gram,step (code R X) (pure f) total,root_gram (pure f i)]
    rfl

def term (F : Mat (Register E L)) (U : Report E) (i : E) :=
  ∫ z, probability R X z (entries F) * cosine R (U.value i) i z ∂prior E

theorem preserves (h : Frame f) (U : I → Report E) :
    ∑ j, term R X (effect R X f j) (report U j) = ∑ j, contribution R (f j) (U j) := by
  rw [Fintype.sum_option]
  have d : term R X (effect R X f none) (report U none) = 0 := by
    funext i
    simp [term,born,recover R X h,RingPOVM.chance,RingJoint.power,entries]
  rw [d,zero_add]
  apply Finset.sum_congr rfl
  intro j _
  funext i
  simp only [term,born,recover R X h,Option.elim_some,RingPOVM.chance,RingJoint.power_pure,
    report,div_mul_eq_mul_div,MeasureTheory.integral_div,contribution]

end RingJointLift
