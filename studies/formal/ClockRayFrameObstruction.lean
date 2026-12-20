import Formal.ClockRayFrameMatch

/-!
Whenever two lists of rays differ only by one common unitary, no continuous decision function has a worst-frame advantage. Both hypotheses use the very same adverse frame.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}

def Same (f g : Y → X → ℂ) :=
  ∃ V : Mat X, BasisChange V ∧ ∀ i, changeBasis V (ray (f i)) = ray (g i)

def Compatible (f g : Y → X → ℂ) (c : Y → ℂ) :=
  (∀ i, Complex.normSq (c i) = 1) ∧
    ∀ i j, dot (f i) (f j) = conj (c i) * c j * dot (g i) (g j)

theorem align (p : Compatible f g c) : Same f g := by
  have e : ∀ i j, dot (f i) (f j) = dot (c i • g i) (c j • g j) := by
    intro i j
    rw [dot_scale_l,dot_scale_r,← mul_assoc,p.2]
  obtain ⟨V,h,a⟩ := (gram (g:=fun i => c i • g i)).mpr e
  refine ⟨V,h,fun i => ?_⟩
  rw [send,a,Quadrature.scaled,p.1 i,one_smul]

def view (f : Y → X → ℂ) (U : Mat X) (i : Y) := changeBasis U (ray (f i))

def rate (D : (Y → Mat X) → ℝ) (f g : Y → X → ℂ) (U : Mat X) :=
  (D (view f U) + 1 - D (view g U)) / 2

omit [Fintype Y] in
theorem obstruction (p : Same f g) {D : (Y → Mat X) → ℝ} (a : Continuous D) :
    ∃ U : Mat X, BasisChange U ∧ rate D f g U ≤ 1/2 := by
  obtain ⟨V,h,r⟩ := p
  have cont : Continuous (view f) := continuous_pi fun _ =>
    (continuous_id.mul continuous_const).mul continuous_id.matrix_conjTranspose
  obtain ⟨U,u,t⟩ := (UnitaryAverage.bases X).exists_isMinOn ⟨1,UnitaryAverage.identity X⟩
    (a.comp cont).continuousOn
  refine ⟨U,u,?_⟩
  have n : view g U = view f (U*V) := by
    funext i
    rw [view,← r,view]
    simp only [changeBasis,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have m : D (view f U) ≤ D (view f (U*V)) := t (UnitaryAverage.compose u h)
  rw [rate,n]
  linarith

end ClockNetwork.RayFrame
