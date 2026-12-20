import Formal.ClockShellSignObstruction

/-!
Unknown starting phase and unknown frame can be combined without changing the admissible class. A negative result holds even at each fixed start.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ShellSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell)
open UnitaryClock (Model embed drive)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}
variable {f g : I → X → ℂ} {p : Equiv.Perm I} {d m : ℕ}
variable {M : Operator (I → Y)} {W : Mat Y} {H : Y → ℝ}

open UnitaryClock (phases)

def score (E : Matrix Y X ℂ) (H : Y → ℝ) (M : Operator (I → Y))
    (f g : I → X → ℂ) (t : ℝ) (W : Mat Y) :=
  RayFrame.chance M (record E f) (record E g) (W * phases H t)

theorem phase_allowed (L H : Y → ℝ) (t : ℝ) : Allowed L (phases H t) := by
  refine ⟨UnitaryClock.shift H t,?_⟩
  rw [Commute,SemiconjBy,Epoch.law,UnitaryClock.phases,Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

theorem remove (u : Allowed L W) (H : Y → ℝ) (t : ℝ) :
    Allowed L (W * phases H (-t)) ∧ W * phases H (-t) * phases H t = W := by
  have k := phase_allowed L H (-t)
  refine ⟨⟨UnitaryAverage.compose u.1 k.1,u.2.mul_right k.2⟩,?_⟩
  rw [mul_assoc,← UnitaryClock.sum_time,neg_add_cancel,UnitaryClock.zero,mul_one]

theorem always (e : Iso E) (k : Shell E L r) (p : RayFrame.Same f g)
    (H : Y → ℝ) (t : ℝ) (M : Operator (I → Y)) :
    ∃ W, Allowed L W ∧ score E H M f g t W ≤ 1/2 := by
  obtain ⟨W,u,b⟩ := adverse e k p M
  obtain ⟨l,a⟩ := remove u H t
  exact ⟨_,l,by rw [score,a];exact b⟩

def Wins (E : Matrix Y X ℂ) (L H : Y → ℝ) (f g : I → X → ℂ) :=
  ∃ M, Fits M ∧ ∀ t W, Allowed L W → 1/2 < score E H M f g t W

theorem exact_test (e : Iso E) (k : Shell E L r) (u : Normal f) (v : Normal g)
    (H : Y → ℝ) : Wins E L H f g ↔ Beats f g := by
  constructor
  · rintro ⟨M,_,w⟩
    apply (criterion u v).mpr
    intro h
    obtain ⟨W,c,b⟩ := always e k h H 0 M
    exact (w 0 W c).not_ge b
  intro a
  obtain ⟨M,p,h⟩ := (test e u v).mpr a
  exact ⟨_,p,fun t _ y => h _ (UnitaryAverage.compose y.1 (UnitaryClock.shift H t))⟩

end ClockNetwork.ShellSign
