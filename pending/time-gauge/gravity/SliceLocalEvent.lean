import SliceAccuracyBound
import SliceLocalWeight

/-! # Eventwise rigidity, including repeated geometry labels -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalWeight
open Pair Accuracy
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ι → Frame} {i₀ i j : ι} {a : V} {h : ℝ} {P : V → ι → Op E} {B : V → Op E}

abbrev AtEvent (F : ι → Frame) (a : V) := {T : Accuracy.Test F // T.z.1 = a}

/-- Agreement includes the orientation on each component of the common patch.
If no shared jet exists at the event, there is no condition there. -/
def Matches (F : ι → Frame) (a : V) (i j : ι) : Prop :=
  ∀ z ∈ Multi.common F, z.1 = a →
    (F i).n z = (F j).n z ∧ (F i).g a = (F j).g a

def measurements (d : Finset (AtEvent F a)) : Set (Row ι) :=
  (fun T : AtEvent F a => Accuracy.raw T.val) '' (↑d : Set (AtEvent F a))

def Covers (d : Finset (AtEvent F a)) : Prop :=
  ∀ T : AtEvent F a, Accuracy.raw T.val ∈ Submodule.span ℝ (measurements d)

theorem choose_event (F : ι → Frame) (a : V) :
    ∃ d : Finset (AtEvent F a), d.card ≤ Fintype.card ι * (Fintype.card ι - 1) ∧
      Covers d := finite_subfamily (fun T : AtEvent F a => T.val)

variable {d : Finset (AtEvent F a)} {D : Device ι}

theorem Covers.between (hd : Covers d) (hne : ¬ Matches F a i j) :
    pick i j ∈ Accuracy.Controlled (measurements d) (Fintype.card ι - 1) := by
  by_contra hn
  apply hne
  intro z hz ha
  have hr (T : Accuracy.Test F) (he : T.z.1 = z.1) : Accuracy.raw T ∈ Accuracy.Controlled (measurements d) 0 :=
    (Submodule.span_le.mpr (fun _ hx => Accuracy.sampled hx)) (hd ⟨T,he.trans ha⟩)
  rw [← ha]
  exact forced_at hz hr hn

theorem Covers.bound (hd : Covers d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Device ι) (t : ℝ), 0 < t → t ≤ 1 →
      Accuracy.Fits (measurements d) D (Accuracy.cost (Fintype.card ι - 1) t) →
      ∀ i j, ¬ Matches F a i j → ‖D.effect i * D.effect j‖ ≤ C*t :=
  bound_pairs _ (fun _ _ hn => hd.between hn)

theorem Covers.exact_iff (hd : Covers d) :
    Accuracy.Fits (measurements d) D 0 ↔ ∀ i j, D.effect i * D.effect j ≠ 0 → Matches F a i j := by
  constructor
  · intro he i j hp
    by_contra hn
    have hx := exact_control (hd.between hn) he
    rw [action_pick] at hx
    exact hp hx
  · rintro he _ ⟨⟨T,hT⟩,_,rfl⟩
    apply le_of_eq
    apply norm_eq_zero.mpr
    change (∑ i, ∑ j, ((Accuracy.raw T (i,j)) : ℂ) • (D.effect i * D.effect j)) = 0
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : D.effect i * D.effect j = 0
    · rw [h,smul_zero]
    have hn := (he i j h _ T.hz hT).1
    simp only [raw,Sample.Binary.cross,hn,(F j).unit _ (T.hz j),neg_neg,
      one_smul,sub_self,Complex.ofReal_zero,zero_smul]

#print axioms choose_event
#print axioms Covers.between
#print axioms Covers.bound
#print axioms Covers.exact_iff

end LocalWeight

end ADM.Slice
