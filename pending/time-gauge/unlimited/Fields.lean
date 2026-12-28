import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/- Operators without a bound. A real gravitational wave can hold any number of quanta, so its energy is no bounded operator. Here the operators are
   linear maps on a space of states that need not be complete, for example smooth functions that fall off fast. Only the solutions have to be
   regular: the operators may be applied to them, and the product rule holds. -/
namespace Fields
open Complex Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An operator on states. It may have no bound. -/
abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := Module.End ℂ E

/-- **The product rule.** V are the regular curves of states on the range D of sizes. The operator O, which changes at the rate O', takes regular curves to regular curves. -/
def Moves (V : Submodule ℂ (ℝ → E)) (D : Set ℝ) (O O' : ℝ → Op E) : Prop :=
  ∀ v ∈ V, ∀ v' : ℝ → E, (∀ s ∈ D, HasDerivWithinAt v (v' s) D s) → (fun s => O s (v s)) ∈ V ∧ ∀ s ∈ D, HasDerivWithinAt (fun s => O s (v s)) (O' s (v s) + O s (v' s)) D s

variable {V : Submodule ℂ (ℝ → E)} {D : Set ℝ} {A A' B B' : ℝ → Op E}

theorem Moves.congr (h : Moves V D A A') (e : ∀ s ∈ D, A' s = B' s) : Moves V D A B' := fun v hv v' d => ⟨(h v hv v' d).1, fun s hs => by rw [← e s hs]; exact (h v hv v' d).2 s hs⟩

theorem Moves.add (h : Moves V D A A') (k : Moves V D B B') : Moves V D (fun s => A s + B s) (fun s => A' s + B' s) := fun v hv v' d => by
  obtain ⟨h1, h2⟩ := h v hv v' d
  obtain ⟨k1, k2⟩ := k v hv v' d
  refine ⟨V.add_mem h1 k1, fun s hs => ((h2 s hs).add (k2 s hs)).congr_deriv ?_⟩
  simp only [LinearMap.add_apply]; abel

theorem Moves.smul (c : ℂ) (h : Moves V D A A') : Moves V D (fun s => c • A s) (fun s => c • A' s) := fun v hv v' d => by
  obtain ⟨h1, h2⟩ := h v hv v' d
  refine ⟨V.smul_mem c h1, fun s hs => ((h2 s hs).const_smul c).congr_deriv ?_⟩
  simp only [LinearMap.smul_apply, smul_add]

theorem Moves.sub (h : Moves V D A A') (k : Moves V D B B') : Moves V D (fun s => A s - B s) (fun s => A' s - B' s) := by
  have := h.add (k.smul (-1))
  simpa only [neg_one_smul, ← sub_eq_add_neg] using this

theorem Moves.mul (h : Moves V D A A') (k : Moves V D B B') : Moves V D (fun s => A s * B s) (fun s => A' s * B s + A s * B' s) := fun v hv v' d => by
  obtain ⟨k1, k2⟩ := k v hv v' d
  obtain ⟨h1, h2⟩ := h _ k1 _ k2
  refine ⟨h1, fun s hs => (h2 s hs).congr_deriv ?_⟩
  simp only [LinearMap.add_apply, Module.End.mul_apply, map_add]; abel

theorem Moves.one : Moves V D (fun _ => (1 : Op E)) (fun _ => 0) := fun v hv v' d => ⟨hv, fun s hs => (d s hs).congr_deriv (by simp)⟩

/-- A regular solution of x' = κ y and y' = -κ (x + T x). -/
structure Solves (V : Submodule ℂ (ℝ → E)) (D : Set ℝ) (κ : ℝ → ℝ) (T : ℝ → Op E) (x y : ℝ → E) : Prop where
  x_in : x ∈ V
  y_in : y ∈ V
  first : ∀ s ∈ D, HasDerivWithinAt x ((κ s : ℂ) • y s) D s
  second : ∀ s ∈ D, HasDerivWithinAt y (-((κ s : ℂ) • (x s + T s (x s)))) D s

/-- **The two companions of a question.** l and m belong to a question that Schrödinger's equation carries along in both parts of the state. These two curves nearly
    solve the whole constraint again. -/
def X (l m : ℝ → Op E) (x y : ℝ → E) (s : ℝ) : E := l s (x s) - m s (y s)
noncomputable def Y (T l m : ℝ → Op E) (x y : ℝ → E) (s : ℝ) : E :=
  (l s + (1 / 2 : ℂ) • (T s * l s - l s * T s)) (y s) + (m s + (1 / 2 : ℂ) • (m s * T s + T s * m s)) (x s)

/-- What is missing. All terms have two factors of the energy, or its rate of change. -/
noncomputable def gap (κ : ℝ → ℝ) (T T' l m : ℝ → Op E) (x y : ℝ → E) (s : ℝ) : E :=
  (-(κ s : ℂ) • ((T s * l s - l s * T s) * T s + (1 / 4 : ℂ) • (T s * (T s * l s - l s * T s) - (T s * l s - l s * T s) * T s)) + (1 / 2 : ℂ) • (m s * T' s + T' s * m s)) (x s) +
    ((κ s / 4 : ℂ) • (T s * (T s * m s - m s * T s) - (T s * m s - m s * T s) * T s) + (1 / 2 : ℂ) • (T' s * l s - l s * T' s)) (y s)

variable {κ : ℝ → ℝ} {T T' l m : ℝ → Op E} {x y : ℝ → E}

/-- **The companions nearly solve the constraint.** The question may be anything, and the energy T need not have a bound. -/
theorem companions (S : Solves V D κ T x y) (hT : Moves V D T T') (hl : Moves V D l fun s => (κ s / 2 : ℂ) • (T s * m s - m s * T s)) (hm : Moves V D m fun s => -(κ s / 2 : ℂ) • (T s * l s - l s * T s)) :
    X l m x y ∈ V ∧ Y T l m x y ∈ V ∧ (∀ s ∈ D, HasDerivWithinAt (X l m x y) ((κ s : ℂ) • Y T l m x y s) D s) ∧
      ∀ s ∈ D, HasDerivWithinAt (Y T l m x y) (-((κ s : ℂ) • (X l m x y s + T s (X l m x y s))) + gap κ T T' l m x y s) D s := by
  have hU := hl.add (((hT.mul hl).sub (hl.mul hT)).smul (1 / 2))
  have hZ := hm.add (((hm.mul hT).add (hT.mul hm)).smul (1 / 2))
  have lx := hl x S.x_in _ S.first
  have my := hm y S.y_in _ S.second
  have Uy := hU y S.y_in _ S.second
  have Zx := hZ x S.x_in _ S.first
  refine ⟨V.sub_mem lx.1 my.1, V.add_mem Uy.1 Zx.1, fun s hs => ((lx.2 s hs).sub (my.2 s hs)).congr_deriv ?_, fun s hs => ((Uy.2 s hs).add (Zx.2 s hs)).congr_deriv ?_⟩
  · simp only [Y, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, map_add, map_neg, map_smul]
    module
  · simp only [X, gap, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, map_add, map_sub, map_neg, map_smul]
    module

/-- The part of a state that the question finds. -/
theorem found (s : ℝ) : X l m x y s + I • Y T l m x y s = (l s + I • m s) (x s + I • y s) + (I / 2 : ℂ) • ((T s * l s - l s * T s) (y s) + (m s * T s + T s * m s) (x s)) := by
  simp only [X, Y, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, map_add, map_smul, smul_add, smul_sub, smul_smul]
  have e : (I * I : ℂ) = -1 := I_mul_I
  rw [e]; module

#print axioms companions
#print axioms found
end Fields
