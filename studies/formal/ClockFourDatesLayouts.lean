import Formal.ClockFourDatesScore

/-!
Attach a fourth label to a triangle or split the ports into two orthogonal pairs. The formulas work for every port labelling and every common start.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FourDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SparseCycle (Best Isolated amplitude)
open SignWindow (Orbit lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {z w : ℂ} {n m i j k t d l s : ℕ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)} {r : Fin 4 → ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) := fun i j => Classical.propDecidable (i=j)

open FrameShell (Iso)
open ShellSign (record)
variable {Y : Type} [Fintype Y] {E : Matrix Y X ℂ} {v : ℝ}


def earlier : Equiv.Perm (Fin 4) where
  toFun := ![0,2,3,1]
  invFun := ![0,3,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def later : Equiv.Perm (Fin 4) where
  toFun := ![3,1,0,2]
  invFun := ![2,1,3,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def sides : Equiv.Perm (Fin 4) where
  toFun := ![0,1,3,2]
  invFun := ![0,1,3,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem rear {i j : ℕ} (u : Orbit f) (q : Gap f t) (p : i < j) (a : j < i+t) :
    dot (f j) (f i) = 0 := by
  rw [← dual (f i) (f j),LastWindow.quiet u q p a,map_zero]

theorem append (u : Orbit f) (y : Orbit g) (m : Mirror f g)
    (h : r ∘ σ = ![i,j,k,l]) (e : dot (f i) (f l)=0) (w : dot (f j) (f l)=0) :
    Value (f ∘ r) (g ∘ r) (LastSignal.success f i j k) := by
  have a : Normal (f ∘ r) := fun i => u.normal _
  have b : Normal (g ∘ r) := fun i => y.normal _
  have c : Mirror (f ∘ r) (g ∘ r) := fun i j => m _ _
  have v : Isolated ((f ∘ r) ∘ σ) turn := by
    rw [Function.comp_assoc,h]
    exact dangling (F:=f ∘ ![i,j,k,l]) e w
  have z := triangleValue a b c v
  have n : Normal ((f ∘ r) ∘ σ) := fun i => u.normal _
  rw [SparseCycle.amplitude,three n,Function.comp_assoc,h] at z
  exact z

theorem opposite (c : Coordinates f n w a b z) (y : Orbit g) (m : Mirror f g)
    (q : Gap f (n+1)) (h : r ∘ σ = span s (n+1) i j)
    (pi : 0 < i) (hi : i < n+1) (pj : 0 < j) (hj : j < n+1) :
    Value (f ∘ r) (g ∘ r) (score f (n+1) i (n+1+j)) := by
  have u := c.source
  have a₁ : Normal (f ∘ r) := fun i => u.normal _
  have b₁ : Normal (g ∘ r) := fun i => y.normal _
  have c₁ : Mirror (f ∘ r) (g ∘ r) := fun i j => m _ _
  have v : Isolated ((f ∘ r) ∘ σ) cross := by
    rw [Function.comp_assoc,h]
    apply alternating
    · exact LastWindow.quiet (i:=s) (j:=s+i) u q (by omega : s < s+i) (by omega)
    · exact rear (i:=s+(n+1+j)) (j:=s+2*(n+1)) u q (by omega : s+(n+1+j) < s+2*(n+1)) (by omega)
  have t := squareValue a₁ b₁ c₁ v
  rw [Function.comp_assoc,h,crossing c q pi hi hj] at t
  rw [score,if_neg (by omega),ratio_eq c pi,Nat.add_sub_cancel_left]
  exact t

end ClockNetwork.FourDates
