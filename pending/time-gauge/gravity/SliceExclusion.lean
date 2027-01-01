import SliceRigid
import SliceQuiet

/-! # A geometric reading on a set of positive outer measure fixes the whole orbit -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {W R Y : Op E} {c δ r t a b : ℝ} {x y : E}


open GroupLaw
variable {Z : ℝ → Op E} {e : ℝ}

theorem Orbit.freeze (hu : GroupLaw U) (ho : Orbit U Y Z)
    (hm : ¬ Attains U r e) (hq : Quiet U Y Y) (t : ℝ) : Z t = Y := by
  rw [ho.expressed hu,mul_assoc,(hu.commutes_of_miss ho.self hm hq t).eq,← mul_assoc,
    ← hu.add,neg_add_cancel,hu.zero,one_mul]

theorem Orbit.square_stationary (hu : GroupLaw U) (ho : Orbit U Y Z)
    (hm : ¬ Attains U r e) {ι : Type*} [Countable ι]
    {G : ι → Pair.Field E} {g : ι → ℝ → X → Block E}
    (hf : 0 < volume {s | ∃ i, SquareFits (G i) (g i) s (Z s)}) (t : ℝ) : Z t = Y :=
  ho.freeze hu hm (ho.quiet_countable hu G g hf (fun _ h => h)) t

theorem Orbit.square_null (hu : GroupLaw U) (ho : Orbit U Y Z)
    (hm : ¬ Attains U r e) (hn : Z a ≠ Z b)
    (G : Pair.Field E) (g : ℝ → X → Block E) :
    volume {s | SquareFits G g s (Z s)} = 0 := by
  by_contra h
  have hq := ho.quiet hu (pos_of_ne_zero h)
  exact hn ((ho.freeze hu hm hq a).trans (ho.freeze hu hm hq b).symm)

/-- Motion on even one pair forces the full numerical range at all times. -/
theorem Orbit.square_unrestricted (hu : GroupLaw U) (ho : Orbit U Y Z)
    {G : Pair.Field E} {g : ℝ → X → Block E}
    (hf : 0 < volume {s | SquareFits G g s (Z s)}) (hn : Z a ≠ Z b)
    (r e : ℝ) : Attains U r e := by
  by_contra hm
  exact (ne_of_gt hf) (ho.square_null hu hm hn G g)

/-- A normalized state of each energy, differentiable at every time with
the same expectation throughout. There is no claim of an eigenvector. -/
theorem GroupLaw.all_histories (hu : GroupLaw U) (hy : IsSelfAdjoint Y)
    (hq : Quiet U Y Y) (hn : ¬ Commute Y (U t)) (e : ℝ) :
    ∃ x w : E, ‖x‖ = 1 ∧ ∀ s : ℝ,
      HasDerivAt (fun d => U d x) (U s w) s ∧ -(⟪U s x,U s w⟫_ℂ).im = e := by
  have ha : Attains U 0 e := by
    by_contra hm
    exact hn (hu.commutes_of_miss hy hm hq t)
  obtain ⟨x,w,hx,hd,he⟩ := ha
  rw [hu.zero,ContinuousLinearMap.one_apply] at he
  exact ⟨x,w,hx,fun s => ⟨hu.at_time hd s,by rw [hu.inner,he]⟩⟩
#print axioms Orbit.freeze
#print axioms Orbit.square_stationary
#print axioms Orbit.square_null
#print axioms Orbit.square_unrestricted
#print axioms GroupLaw.all_histories

end ADM.Slice
