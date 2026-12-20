import Formal.ClockFourDatesBridge

/-!
A score certificate remains valid after an arbitrary isometric embedding. This permits simultaneous use for the logical clock and for its stationary realization.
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


def Value (F G : Fin 4 → X → ℂ) (v : ℝ) : Prop :=
  ∀ (Y : Type) [Fintype Y] (E : Matrix Y X ℂ), Iso E → Best (record E F) (record E G) v

theorem Value.original (h : Value F G v) : Best F G v := by
  have a : Iso (1 : Mat X) := by rw [FrameShell.Iso,Matrix.conjTranspose_one,Matrix.one_mul]
  have y (r : Fin 4 → X → ℂ) : ShellSign.record (1 : Mat X) r = r := by
    funext j
    exact Matrix.one_mulVec _
  have b := h X (1 : Mat X) a
  rw [y F,y G] at b
  exact b

theorem zero (h : RayFrame.Same F G) : Value F G (1/2) := by
  intro Y _ E k
  obtain ⟨M,m,r⟩ := RayFrame.blind (record E F) (record E G)
  refine ⟨⟨_,m,fun U _ => r U⟩,fun N _ => ?_⟩
  have b : FrameShell.Shell E (fun _ => 0) 0 := fun _ _ _ => rfl
  obtain ⟨U,u,y⟩ := ShellSign.adverse k b h N
  exact ⟨_,u.1,y⟩

theorem mirrored (e : Iso E) (k : Mirror F G) : Mirror (record E F) (record E G) :=
  fun i j => by simp only [ShellSign.record,ShellSign.inner e,k i j]

theorem isolated (e : Iso E) (h : Isolated F p) : Isolated (record E F) p :=
  ⟨h.distinct,fun k a b => by rw [ShellSign.loop e]; exact h.only k a b⟩

theorem triangleValue (u : Normal F) (y : Normal G) (r : Mirror F G)
    (h : Isolated (F ∘ σ) turn) :
    Value F G (1/2+amplitude (F ∘ σ) turn/Real.sqrt 3) := by
  intro Y _ E k
  have a : Isolated (record E F ∘ σ) turn := isolated k h
  have b := SparseCycle.three_ports (ShellSign.normal k u) (ShellSign.normal k y)
    (mirrored k r) σ a cubic
  have w : record E F ∘ σ = record E (F ∘ σ) := rfl
  rw [w,SparseCycle.amplitude,ShellSign.loop k] at b
  exact b

theorem squareValue (u : Normal F) (y : Normal G) (r : Mirror F G)
    (h : Isolated (F ∘ σ) cross) :
    Value F G (1/2+amplitude (F ∘ σ) cross/2) := by
  intro Y _ E k
  have a : Isolated (record E F ∘ σ) cross := isolated k h
  have b := SparseCycle.four_ports (ShellSign.normal k u) (ShellSign.normal k y)
    (mirrored k r) σ a quartic
  have w : record E F ∘ σ = record E (F ∘ σ) := rfl
  rw [w,SparseCycle.amplitude,ShellSign.loop k] at b
  exact b

end ClockNetwork.FourDates
