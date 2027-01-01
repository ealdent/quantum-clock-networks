import TorusOsgoodLines

/-! # The annihilator and creator for the conjugated Bargmann realization
The raw coordinate z is proportional to Q+iP. The analyzed wave is
antiholomorphic in z, so annihilation differentiates with respect to z. -/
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

variable {f g : CF κ}

def Lines (f : CF κ) := ∀ v, Line v f (along v f)

theorem WPoly.lines (hf : WPoly f) : Lines f := hf.line

theorem smooth_lines [Fintype κ] (hf : Differentiable ℝ f) : Lines f :=
  fun _ z => ((hf z).hasFDerivAt.hasLineDerivAt _).lineDifferentiableAt.hasLineDerivAt

theorem Lines.mul (hf : Lines f) (hg : Lines g) : Lines (fun z => f z * g z) := by
  intro v
  rw [((hf v).mul (hg v)).eq]
  exact (hf v).mul (hg v)

theorem Lines.star (hf : Lines f) : Lines (fun z => conj (f z)) := by
  intro v
  rw [(hf v).star.eq]
  exact (hf v).star

variable [DecidableEq κ]
def axis (i : κ) (a : ℂ) : κ → ℂ := Pi.single i a

def partialZ (s : ℂ) (i : κ) (f : CF κ) : CF κ := fun z =>
  (along (axis i 1) f z + s * along (axis i Complex.I) f z)/2

abbrev annihilate (i : κ) := partialZ (-Complex.I) i
abbrev barD (i : κ) := partialZ Complex.I i

def create (i : κ) (f : CF κ) : CF κ := fun z => z i * f z - barD i f z

theorem WPoly.partial (hf : WPoly f) (s : ℂ) (i : κ) : WPoly (partialZ s i f) :=
  ((hf.der _).add ((WPoly.scalar s).mul (hf.der _))).div _

theorem WPoly.create (hf : WPoly f) (i : κ) : WPoly (Osgood.create i f) :=
  ((WPoly.direct i).mul hf).sub (hf.partial _ _)

theorem partialZ_mul (hf : Lines f) (hg : Lines g) (s : ℂ) (i : κ) :
    partialZ s i (fun z => f z * g z) =
      fun z => partialZ s i f z * g z + f z * partialZ s i g z := by
  unfold partialZ
  rw [((hf (axis i 1)).mul (hg _)).eq,((hf (axis i Complex.I)).mul (hg _)).eq]
  funext z
  ring

theorem partialZ_sub (hf : WPoly f) (hg : WPoly g) (s : ℂ) (i : κ) :
    partialZ s i (fun z => f z - g z) = fun z => partialZ s i f z - partialZ s i g z := by
  have e (v) : along v (fun z => f z - g z) = fun z => along v f z - along v g z :=
    Line.eq fun z => (hf.line v z).sub (hg.line v z)
  unfold partialZ
  rw [e,e]
  funext z
  ring

theorem WPoly.der_partial (hf : WPoly f) (v : κ → ℂ) (s : ℂ) (i : κ) :
    along v (partialZ s i f) = partialZ s i (along v f) := by
  unfold partialZ
  have e : Line v (fun z => (along (axis i 1) f z + s * along (axis i Complex.I) f z)/2)
      (fun z => (along v (along (axis i 1) f) z + s * along v (along (axis i Complex.I) f) z)/2) :=
    fun z => (((hf.der _).line v z).add (((hf.der _).line v z).const_mul s)).div_const _
  rw [e.eq,hf.interchange v (axis i 1),hf.interchange v (axis i Complex.I)]

theorem WPoly.partial_comm (hf : WPoly f) (s t : ℂ) (i j : κ) :
    partialZ s i (partialZ t j f) = partialZ t j (partialZ s i f) := by
  funext z
  conv_lhs => rw [partialZ,hf.der_partial,hf.der_partial]
  conv_rhs => rw [partialZ,hf.der_partial,hf.der_partial]
  unfold partialZ
  rw [hf.interchange (axis j 1) (axis i 1),hf.interchange (axis j 1) (axis i Complex.I),
    hf.interchange (axis j Complex.I) (axis i 1),hf.interchange (axis j Complex.I) (axis i Complex.I)]
  ring

#print axioms WPoly.partial_comm
end ADM.Quantum.Osgood
