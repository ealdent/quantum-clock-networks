import SliceLocalObservation
import SliceLinearGroups

/-! # Fix an event while retaining its whole slope patch -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalWeight
open Pair Cone Sample.Binary
variable {ι : Type} [Fintype ι] {F : ι → Frame} {a : V} {i j : ι}

/-- Copy the entire slope patch at a to every event. The auxiliary frame
is used only to identify coefficients at a. -/
def fixedEvent (F : ι → Frame) (a : V) (i : ι) : Frame where
  dom := (fun z : Jet => (a,z.2)) ⁻¹' (F i).dom
  isOpen := (F i).isOpen.preimage (continuous_const.prodMk continuous_snd)
  g := fun _ => (F i).g a
  n := fun z => (F i).n (a,z.2)
  up := fun z => (F i).up (a,z.2)
  smooth := (F i).smooth.comp (contDiff_const.prodMk contDiff_snd).contDiffOn
    (fun _ h => h)
  smoothUp := (F i).smoothUp.comp (contDiff_const.prodMk contDiff_snd).contDiffOn
    (fun _ h => h)
  sym := fun z hz => (F i).sym (a,z.2) hz
  unit := fun z hz => (F i).unit (a,z.2) hz
  orth := fun z hz => (F i).orth (a,z.2) hz
  pos := fun z hz => (F i).pos (a,z.2) hz
  raise := fun z hz => (F i).raise (a,z.2) hz

theorem label_geometry {z : Jet} (hn : Label F i = Label F j) (hz : z ∈ Multi.common F) :
    (F i).n z = (F j).n z ∧ (F i).g z.1 = (F j).g z.1 := by
  have he : (F i).n =ᶠ[𝓝 z] (F j).n :=
    ((Multi.common_open F).eventually_mem hz).mono fun w hw => congrFun hn ⟨w,hw⟩
  have hu := he.self_of_nhds
  refine ⟨hu,recover_normal (hz i) (hz j) hu ?_⟩
  intro l _
  have eq : z.2 (cross (F i) (F i) z l) = z.2 (cross (F j) (F j) z l) := by
    rw [← mixed_normal (hz i),← mixed_normal (hz j),he.fderiv_eq,hu]
  simp only [cross,(F i).unit _ (hz i),(F j).unit _ (hz j),neg_neg,one_smul] at eq
  exact congrArg l (tangent_injective (hz i) eq)

theorem matches_iff :
    Matches F a i j ↔ Label (fixedEvent F a) i = Label (fixedEvent F a) j := by
  constructor
  · intro hm
    funext z
    exact (hm (a,z.val.2) z.property rfl).1
  · intro he z hz ha
    subst a
    exact label_geometry (F:=fixedEvent F z.1) (z:=z) he (fun i => hz i)

def relocate (U : Accuracy.Test (fixedEvent F a)) : AtEvent F a :=
  ⟨⟨(a,U.z.2),U.hz,U.k,U.m⟩,rfl⟩

omit [Fintype ι] in
theorem relocate_raw (U : Accuracy.Test (fixedEvent F a)) :
    Accuracy.raw (relocate U).val = Accuracy.raw U := rfl

#print axioms label_geometry
#print axioms matches_iff
#print axioms relocate_raw

end LocalWeight

end ADM.Slice
