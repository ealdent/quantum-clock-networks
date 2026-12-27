import Formal.ClockFrameShellSamples

/-!
The logical optimum is unchanged by embedding in a stationary bipartite clock and allowing arbitrary full-space detectors. A single sharp conserving binary measurement attains it.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FrameShell
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open CycleProbe (Three changeBasis)
open ExchangeRead (shifted)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K]
variable {V : Matrix Y X ℂ} {W : Matrix K Z ℂ} {A B U : Mat X} {T : Operator Y}
variable {F H : X → ℝ} {s t : ℝ} {i j : X}
variable {L : Mat (Lab X)} {M : Operator (Three (Lab X))}

def Exact (F : X → ℝ) (A : Mat X) (s v : ℝ) :=
  (∃ M : Operator (Three (Lab X)), Storage.Sharp M ∧
    Commute (Epoch.law (CycleProbe.total (energy F))) (mat M) ∧
    ∀ t L, Valid F L → rate M F A s t L = v) ∧
    ∀ M, Effect M → ∀ t, ∃ L, Valid F L ∧ rate M F A s t L ≤ v

theorem order (p : Binary F) (h : State A) (s : ℝ) :
    Exact F A s (FrameOrder.success F A s) := by
  obtain ⟨⟨T,g,_,a⟩,b⟩ := FrameOrder.order h F s
  have e := isometry (encoded F)
  refine ⟨⟨meter _ T,sharp e g,conserved (total (shell p)) T,?_⟩,?_⟩
  · intro t L v
    obtain ⟨u,r⟩ := all p v
    rw [lower (U:=inner F L) r,a _ _ u]
  intro M m t
  obtain ⟨U,u,r⟩ := b _ (valid e m) t
  refine ⟨_,any p u,?_⟩
  rw [upper (U:=U) (fun B => on_image (encoded F) B U)]
  exact r

theorem discrete (d : ℕ) : Binary (SpreadPair.field d) := by
  rintro (⟨i,j⟩|x)
  · fin_cases i <;> simp [SpreadPair.field,SpreadPair.energy]
  exact Or.inl rfl

theorem attain {d : ℕ} {α : ℕ → ℝ} (p : CycleSpread.ListOf d α)
    (q : ∑ i ∈ range d, α i = 1) :
    let F := SpreadPair.field d
    let A := SpreadPair.clock d α
    let s := SpreadPair.step
    (∀ t, State (lab F A t) ∧ ExchangeRead.Stationary (energy F) (lab F A t) ∧
      keepLeft (lab F A t) = keepLeft (send (includeAt F) A) ∧
      keepRight (lab F A t) = keepRight (send (includeAt F) A)) ∧
    (∀ t L, Valid F L → State (bundle F A s t L) ∧
      ExchangeRead.Stationary (CycleProbe.total (energy F)) (bundle F A s t L)) ∧
    Exact F A s (SpreadPair.limit d α) := by
  have h := SpreadPair.normalized p q
  refine ⟨physical (discrete d) h,fun _ _ v => stable (discrete d) h v _ _,?_⟩
  rw [← SpreadPair.exact_rate p]
  exact order (discrete d) h _

end ClockNetwork.FrameShell
