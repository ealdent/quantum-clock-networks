import TorusOsgoodWirtinger

/-! # Canonical relations on polynomial Gaussian vectors -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
open AntiWick.Infinite (analyze law plane density coeff mode)
open Bargmann (mono)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 650000
variable {κ : Type}

variable [DecidableEq κ] {f g : CF κ}

theorem bar_coord (i j : κ) : barD i (fun z => z j) = (fun _ => 0) := by
  unfold barD partialZ
  rw [(line_coord _ _).eq,(line_coord _ _).eq]
  by_cases h : j = i <;> simp [axis,Pi.single_apply,h]

theorem ann_coord (i j : κ) :
    annihilate i (fun z => z j) = (fun _ => if i = j then 1 else 0) := by
  unfold annihilate partialZ
  rw [(line_coord _ _).eq,(line_coord _ _).eq]
  by_cases h : j = i
  · subst j; simp [axis]
  · simp [axis,h,Ne.symm h]

theorem ann_inverse (i j : κ) :
    annihilate i (fun z => conj (z j)) = (fun _ => 0) := by
  unfold annihilate partialZ
  rw [(line_coord _ _).star.eq,(line_coord _ _).star.eq]
  by_cases h : j = i <;> simp [axis,Pi.single_apply,h]

theorem ann_const (i : κ) (a : ℂ) :
    annihilate i (fun _ => a) = (fun _ => 0) := by
  unfold annihilate partialZ
  rw [(line_const _ _).eq,(line_const _ _).eq]
  simp

theorem partial_create (hf : WPoly f) (s : ℂ) (i j : κ) :
    partialZ s i (create j f) =
      fun z => partialZ s i (fun w => w j) z * f z + create j (partialZ s i f) z := by
  unfold create barD
  rw [partialZ_sub ((WPoly.direct _).mul hf) (hf.partial _ _),
    partialZ_mul (WPoly.direct _).lines hf.lines,hf.partial_comm s Complex.I i j]
  funext z
  ring

theorem ann_create (hf : WPoly f) (i j : κ) :
    annihilate i (create j f) =
      fun z => (if i = j then (1:ℂ) else 0)*f z + create j (annihilate i f) z := by
  have e := ann_coord i j
  unfold annihilate at *
  rw [partial_create hf,e]

theorem bar_create (hf : WPoly f) (i j : κ) :
    barD i (create j f) = create j (barD i f) := by
  have e := bar_coord i j
  unfold barD at *
  rw [partial_create hf,e]
  simp

theorem create_comm (hf : WPoly f) (i j : κ) :
    create i (create j f) = create j (create i f) := by
  funext z
  change z i * create j f z - barD i (create j f) z =
    z j * create i f z - barD j (create i f) z
  rw [bar_create hf,bar_create hf]
  unfold create barD
  rw [hf.partial_comm Complex.I Complex.I i j]
  ring

theorem create_times (hf : WPoly f) (i : κ) (c : ℂ) :
    create i (fun z => c*f z) = fun z => c * create i f z := by
  unfold create barD
  rw [partialZ_mul (WPoly.scalar _).lines hf.lines]
  unfold partialZ
  rw [(line_const _ _).eq,(line_const _ _).eq]
  funext z
  ring

#print axioms ann_create
#print axioms create_comm
end ADM.Quantum.Osgood
