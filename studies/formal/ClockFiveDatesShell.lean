import Formal.ClockFiveDatesSeparation

/-!
On independent stationary pairs the advantage survives any common real start. At each start every unrestricted triple test has a strictly worse permitted frame.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)
variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}
open SignWindow (Orbit lag)
open LastWindow (Coordinates Witness Gap)
open LateSign (echo)
variable {l : ℕ}

open ShellSign (record dates outcome)
open UnitaryClock (Model total)

theorem encoded {B : Matrix Y X ℂ} (h : FrameShell.Iso B)
    (u : Normal r) (v : Normal s) (k : Mirror r s) (p : Sparse r) :
    ∃ M, Fits M ∧ ∀ V, BasisChange V →
      RayFrame.chance M (record B r) (record B s) V = 1/2 + |signed r|/Real.sqrt 3 := by
  have a : Sparse (record B r) := by
    constructor <;> simp only [ShellSign.record,ShellSign.inner h,p.a,p.b,p.c,p.d]
  have b : Mirror (record B r) (record B s) := fun i j => by
    simp only [ShellSign.record,ShellSign.inner h,k _ _]
  have l : signed (record B r) = signed r := by
    simp only [signed,triangle,chain,ShellSign.record,ShellSign.inner h]
  rw [← l]
  exact reader (ShellSign.normal h u) (ShellSign.normal h v) b a

def Achievable (C : Model U) (x : X → ℂ) (t j : ℕ) (v : ℝ) :=
  let D := dates (plan t j)
  ∃ M, Fits M ∧ ∀ τ W, BasisChange W → outcome C x D (-D) M τ W = v

theorem physical (u : BasisChange U) (e : dot x x = 1) (C : Model U)
    (c : Coordinates (SignWindow.run U x) n w a b z) (q : Gap (SignWindow.run U x) (n+1))
    (p : 0 < j) (h : j < n+1) :
    Achievable C x (n+1) j (score (SignWindow.run U x) (n+1)) := by
  have r := SignWindow.clock u e
  obtain ⟨M,k,m⟩ := encoded (UnitaryClock.encoded C)
    (normal r (n+1) j) (normal (SignWindow.opposite u e) _ _)
    (mirror (SignWindow.mirror u e) _ _) (sparse r q p h)
  refine ⟨M,k,fun τ W y => ?_⟩
  rw [ShellSign.actual,ShellSign.positive,ShellSign.negative,ShellSign.score,← formula c p h]
  exact m _ (UnitaryAverage.compose y (UnitaryClock.shift _ τ))

local instance (priority := 2000) : DecidableEq (Fin 3) :=
  fun i j => Classical.propDecidable (i=j)

def DefeatsTriples (C : Model U) (x : X → ℂ) (t : ℕ) (v : ℝ) :=
  ∀ l i j k, i ∈ Set.Icc l (l+2*t) → j ∈ Set.Icc l (l+2*t) → k ∈ Set.Icc l (l+2*t) →
    let D := dates (LastSignal.calendar i j k)
    ∀ M, Effect M → ∀ τ, ∃ W, ShellSign.Allowed (total C) W ∧ outcome C x D (-D) M τ W < v

theorem separation (u : BasisChange U) (e : dot x x = 1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 3 ≤ d)
    (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) :
    let t := d-1
    let v := score (SignWindow.run U x) t
    DefeatsTriples C x t v ∧ ∀ j, 0 < j → j < t → Achievable C x t j v := by
  have r := (LastWindow.shell u e C d₀ (by omega)).mp q
  obtain ⟨n,k⟩ := Nat.exists_eq_succ_of_ne_zero (show d-1 ≠ 0 by omega)
  rw [k] at r
  dsimp only
  rw [k]
  obtain ⟨_,_,_,_,c⟩ := LastWindow.model (SignWindow.clock u e) (by omega) r.1
  refine ⟨?_,fun _ a b => physical u e C c r.1 a b⟩
  intro l i j y a b g D M m τ
  obtain ⟨W,x,t⟩ := (LastSignal.physical C e i j y).2 M m τ
  exact ⟨W,x,t.trans_lt (dominates c r l i j y a b g)⟩

end ClockNetwork.FiveDates
