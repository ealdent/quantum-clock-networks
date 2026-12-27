import Formal.ClockBatchReadPlan

/-!
Both decisions for the tail use the same port layout. It can therefore be reused, so a binary split costs only the three new ports.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BatchRead
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (mat op)
open scoped ComplexOrder MatrixOrder Matrix Kronecker ComplexConjugate
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {T : Operator X} {M N : Operator Y} {A ρ : Mat X} {B σ : Mat Y}
variable {F : X → ℝ} {G : Y → ℝ}
variable {P : Operator (I → X)} {Q R : Operator (J → X)}
open OddPath (Family table observe)
open ClockTrials (Law step report repeatAt)
variable {D E : Law Bool Bool} {u : Bool × ℝ}
variable {l : Layout} {n : ℕ} {Z : Type} [Fintype Z]

local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)

theorem first (u : Bool × ℝ) (d : Realizes X l D) (e : Realizes X l E) :
    Realizes X (prepend u l) (step (fun x => x u.1 u.2) D E) := by
  obtain ⟨Q,q,m⟩ := d
  obtain ⟨R,r,h⟩ := e
  obtain ⟨T,g,t⟩ := assemble (OddProbe.available (X × X) u.1) q r
  refine ⟨T,g,fun v a b => ?_⟩
  have z : (fun i => v ((prepend u l).date i)) =
      Sum.elim (fun i => v (OddProbe.slots u.2 i)) (fun j => v (l.date j)) := by
    funext i
    cases i <;> rfl
  have w : observe (prepend u l).date T v =
      table v u.1 u.2 * observe l.date Q v + (1-table v u.1 u.2) * observe l.date R v := by
    rw [observe,z,t _ _ (a u.2)]
    rfl
  rw [ClockTrials.step,← m v a b,← h v a b,w]
  cases b <;> simp only [outcome,if_true,Bool.false_eq_true,if_false]
  ring

def block (u : Bool × ℝ) (l : Layout) : ℕ → Layout
  | 0 => l
  | n+1 => prepend u (block u l n)

theorem count (u : Bool × ℝ) (l : Layout) (n : ℕ) :
    size (block u l n) = 3*n + size l := by
  induction n with
  | zero => simp [block]
  | succ n ih => rw [block,ports,ih];omega

theorem repeats {G : ℝ → Law Bool Bool} (h : ∀ x, Realizes X l (G x))
    (u : Bool × ℝ) (n : ℕ) (z : ℝ) : Realizes X (block u l n) (repeatAt u G n z) := by
  induction n generalizing z with
  | zero => exact h z
  | succ n ih =>
    have k : repeatAt u G (n+1) z = step (fun x => x u.1 u.2)
        (repeatAt u G n (z+1)) (repeatAt u G n z) := by
      funext x y
      simp only [ClockTrials.step,repeatAt,LampTrials.average,zero_mul,sub_zero,one_mul,zero_add]
    rw [k,block]
    exact first u (ih (z+1)) (ih z)

end ClockNetwork.BatchRead
