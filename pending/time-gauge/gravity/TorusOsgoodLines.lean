import TorusOsgoodPoly

/-! # Real lines through the complex Gaussian coordinates -/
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

variable {f g f' g' : CF κ} {v w : κ → ℂ}

def along (v : κ → ℂ) (f : CF κ) : CF κ := fun z => lineDeriv ℝ f z v

def Line (v : κ → ℂ) (f f' : CF κ) : Prop :=
  ∀ z, HasDerivAt (fun t : ℝ => f (z + t • v)) (f' z) 0

theorem Line.eq (h : Line v f f') : along v f = f' := by
  funext z
  exact (h z).deriv

theorem line_const (v : κ → ℂ) (a : ℂ) : Line v (fun _ => a) (fun _ => 0) :=
  fun _ => hasDerivAt_const 0 a

theorem line_coord (v : κ → ℂ) (i : κ) :
    Line v (fun z => z i) (fun _ => v i) := by
  intro z
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (v i)).const_add (z i))

theorem Line.star (hf : Line v f f') :
    Line v (fun z => conj (f z)) (fun z => conj (f' z)) :=
  fun z => Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (hf z)

theorem Line.add (hf : Line v f f') (hg : Line v g g') :
    Line v (fun z => f z + g z) (fun z => f' z + g' z) := fun z => (hf z).add (hg z)

theorem Line.mul (hf : Line v f f') (hg : Line v g g') :
    Line v (fun z => f z * g z) (fun z => f' z*g z + f z*g' z) := by
  intro z
  simpa using (hf z).mul (hg z)

theorem WPoly.direction (hf : WPoly f) (v : κ → ℂ) :
    Line v f (along v f) ∧ WPoly (along v f) := by
  induction hf with
  | scalar c => rw [(line_const _ _).eq]; exact ⟨line_const _ _,.scalar _⟩
  | direct i => rw [(line_coord _ _).eq]; exact ⟨line_coord _ _,.scalar _⟩
  | inverse i => rw [(line_coord _ _).star.eq]; exact ⟨(line_coord _ _).star,.scalar _⟩
  | add _ _ ih ik => rw [(ih.1.add ik.1).eq]; exact ⟨ih.1.add ik.1,ih.2.add ik.2⟩
  | mul hf hg ih ik =>
    rw [(ih.1.mul ik.1).eq]
    exact ⟨ih.1.mul ik.1,(ih.2.mul hg).add (hf.mul ik.2)⟩

theorem WPoly.line (hf : WPoly f) (v : κ → ℂ) : Line v f (along v f) :=
  (hf.direction v).1

theorem WPoly.der (hf : WPoly f) (v : κ → ℂ) : WPoly (along v f) :=
  (hf.direction v).2

theorem WPoly.interchange (hf : WPoly f) (v w : κ → ℂ) :
    along v (along w f) = along w (along v f) := by
  induction hf with
  | scalar c => rw [(line_const w _).eq,(line_const v _).eq,(line_const v _).eq,
      (line_const w _).eq]
  | direct i => rw [(line_coord w _).eq,(line_coord v _).eq,(line_const v _).eq,
      (line_const w _).eq]
  | inverse i => rw [(line_coord w _).star.eq,(line_coord v _).star.eq,
      (line_const v _).eq,(line_const w _).eq]
  | add hf hg ih ik =>
    rw [((hf.line w).add (hg.line w)).eq,((hf.line v).add (hg.line v)).eq,
      (((hf.der w).line v).add ((hg.der w).line v)).eq,
      (((hf.der v).line w).add ((hg.der v).line w)).eq,ih,ik]
  | mul hf hg ih ik =>
    rw [((hf.line w).mul (hg.line w)).eq,((hf.line v).mul (hg.line v)).eq,
      ((((hf.der w).line v).mul (hg.line v)).add ((hf.line v).mul ((hg.der w).line v))).eq,
      ((((hf.der v).line w).mul (hg.line w)).add ((hf.line w).mul ((hg.der v).line w))).eq,ih,ik]
    funext z
    abel

#print axioms WPoly.direction
#print axioms WPoly.interchange
end ADM.Quantum.Osgood
