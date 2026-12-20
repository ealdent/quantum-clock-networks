import Formal.ClockOrbitReadDelay

/-!
One slot is delayed, with all other slots at the same
baseline. Compute the alternating response on a spanning
family for the support, for each of the two inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrbitRead
open Readout Resonance Register Offset Apparatus Grouped

open CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

def delays (k : S) (s : ℝ) (j : S) := if j = k then s else 0

def signal (F : Z → ℝ) (a : S → ℝ) (f : Bool) :=
  alternating (schedule F a f 1)

theorem null (g : Circuit ρ S) (F : Z → ℝ) (a : S → ℝ) (f : Bool)
    (v : S → Z → ℂ) :
    signal F a f (emit (schedule F a (!f) 1) (columns ρ v)) = 0 := by
  have b : phased (schedule F a (!f) 1) (schedule F a f 1) ρ v = table ρ S v := by
    ext i j : 1
    rw [phased,CircuitRead.table,Matrix.of_apply,Matrix.of_apply,undo,one_mul]
  rw [signal,determinant,b,singular g]

theorem shifted (F : Z → ℝ) (s : ℝ) (f : Bool) (k : S) (ρ : Mat Z) (v : S → Z → ℂ) :
    signal F (delays k s) f (emit (schedule F (delays k s) f 1) (columns ρ v)) =
      (perturb ρ F (doublePhase s f) k v).det := by
  rw [signal,determinant]
  congr 1
  ext i j : 1
  rw [phased,perturb,Matrix.of_apply,Matrix.of_apply,twice,delays]
  by_cases n : j = k
  · rw [if_pos n,if_pos n]
  rw [if_neg n,if_neg n]
  have e : ToneRead.signed f 0 = 0 := by cases f <;> simp [ToneRead.signed]
  simp [doublePhase,e,ToneRead.spin,rotation]

theorem detected (h : Minimal F ρ S) (b : ExchangeRead.Short F s)
    (k l : S) (e : F k ≠ F l) (f : Bool) :
    ∃ v, signal F (delays k s) f (emit (schedule F (delays k s) f 1) (columns ρ v)) ≠ 0 := by
  obtain ⟨v,g⟩ := nonsingular h k l (separates b e f) (nonzero s f _)
  exact ⟨v,by rw [shifted];exact g⟩

end ClockNetwork.OrbitRead
