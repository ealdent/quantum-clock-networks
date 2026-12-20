import Formal.ClockFourDatesValue

/-!
An explicit probability for a window with both endpoints. The additional coefficient depends only on the return probability and the distance between the two internal dates.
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


def mass (f : ℕ → X → ℂ) (t : ℕ) := ‖SignWindow.lag f t‖^2
def radius (f : ℕ → X → ℂ) (t : ℕ) := |(triangle f t t).im|
def center (f : ℕ → X → ℂ) (t : ℕ) := 1/2 + radius f t / Real.sqrt 3

def ratio (r : ℝ) (t i j : ℕ) :=
  if j < t+i then 0 else if j=t+i then 1-r else (1-r)^2*r^(j-(t+i)-1)

def score (f : ℕ → X → ℂ) (t i j : ℕ) :=
  if i=t ∨ j=t then center f t else 1/2 + ratio (mass f t) t i j * radius f t / 2

theorem ratio_eq (c : Coordinates f n w a b z) (p : 0 < i) (j : ℕ) :
    ratio (mass f (n+1)) (n+1) i j = scale a b i (j-(n+1)) := by
  have y : 1-a^2=b^2 := by linarith [c.law.norm]
  rw [ratio,mass,← c.first,scale]
  rcases lt_trichotomy j (n+1+i) with h|h|h
  · rw [if_pos h,if_pos (by omega)]
  · rw [if_neg (by omega),if_pos h,if_neg (by omega),
      show j-(n+1)-i=0 by omega,factor,abs_one,mul_one,y]
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (show j-(n+1)-i ≠ 0 by omega)
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),e,factor,
    abs_mul,abs_neg,abs_of_nonneg (sq_nonneg b),abs_of_nonneg (by positivity),y,
    show j-(n+1+i)-1=k by omega]
  ring

theorem below {R S : ℝ} (k : R ≤ 1) (p : 0 < S) : 1/2 + R*S/2 < 1/2+S/Real.sqrt 3 := by
  have y : Real.sqrt 3 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  exact add_lt_add_left ((div_le_div_of_nonneg_right
    (mul_le_of_le_one_left p.le k) (by norm_num : (0:ℝ) ≤ 2)).trans_lt
      (div_lt_div_of_pos_left p (by positivity) y)) _

theorem equality (c : Coordinates f n w a b z) (q : Witness f (n+1)) (p : 0 < i) (j : ℕ) :
    score f (n+1) i j ≤ center f (n+1) ∧
      (score f (n+1) i j = center f (n+1) ↔ i=n+1 ∨ j=n+1) := by
  have e := ratio_eq c p j
  have k := below (e.le.trans (small c.law.norm i (j-(n+1))).2) (abs_pos.mpr q.2)
  unfold score
  split
  · exact ⟨le_rfl,iff_of_true rfl (by assumption)⟩
  exact ⟨k.le,iff_of_false k.ne (by assumption)⟩

end ClockNetwork.FourDates
