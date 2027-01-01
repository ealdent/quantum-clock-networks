import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic

/-! # Finite real phase space and creation/annihilation derivatives -/
noncomputable section
namespace ADM.Quantum.Bargmann
open Filter Set
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 120000

variable {ι : Type}

abbrev Phase (ι : Type) := ℝ × (ι → ℂ)
abbrev Label (ι : Type) := ι × Bool

def origin (s : ℝ) : Phase ι := (s,0)

def flip (l : Label ι) : Label ι := (l.1,!l.2)

def twist (a : ι → ℂ) (x : Phase ι) : Phase ι := (x.1, fun i => a i * x.2 i)

def char (a : ι → ℂ) (w : List (Label ι)) : ℂ :=
  (w.map (fun l => if l.2 then conj (a l.1) else a l.1)).prod

@[simp] theorem flip_flip (l : Label ι) : flip (flip l) = l := by simp [flip]
@[simp] theorem twist_origin (a : ι → ℂ) (s : ℝ) :
    twist a (origin s) = origin s := by simp [twist,origin]; rfl
@[simp] theorem char_nil (a : ι → ℂ) : char a [] = 1 := rfl
@[simp] theorem char_cons (a : ι → ℂ) (l : Label ι) (w : List (Label ι)) :
    char a (l :: w) = (if l.2 then conj (a l.1) else a l.1) * char a w := rfl

/-- True selects the creation derivative ∂/∂z̄ and false the annihilation derivative ∂/∂z. -/
def D [Fintype ι] [DecidableEq ι] (l : Label ι) (f : Phase ι → ℂ) (x : Phase ι) : ℂ :=
  (fderiv ℝ f x (0, Pi.single l.1 1) +
    (if l.2 then Complex.I else -Complex.I) * fderiv ℝ f x (0, Pi.single l.1 Complex.I)) / 2

variable [Fintype ι] [DecidableEq ι]

def jet (w : List (Label ι)) (f : Phase ι → ℂ) : Phase ι → ℂ :=
  match w with
  | [] => f
  | l :: w => D l (jet w f)

@[simp] theorem jet_nil (f : Phase ι → ℂ) : jet [] f = f := rfl
@[simp] theorem jet_cons (l : Label ι) (w : List (Label ι)) (f : Phase ι → ℂ) :
    jet (l :: w) f = D l (jet w f) := rfl

#print axioms jet_cons
#print axioms twist_origin
end ADM.Quantum.Bargmann
