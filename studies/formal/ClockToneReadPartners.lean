import Formal.ClockToneReadBank

/-!
Correlate each basis component with the matching state
of a partner carrying the opposite energy. Every component
of the correlated subspace has zero total energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ToneRead
open Readout Resonance Register Offset Apparatus Grouped

open Real DualTone ClockTrials
open scoped ComplexConjugate
variable {x y r β t δ ε : ℝ} {p q n : ℕ} {z : ℂ} {f j : Bool}
variable {w : Index → ℝ}
open Witness Selection Monitor

abbrev Joint := Site × Site

def energy (r : ℝ) (i : Site) : ℝ :=
  (if i.1 then 1 else 0) + if i.2 then r else 0

def totalLaw (r : ℝ) := joined (paint (energy r)) (paint (fun i => -energy r i))

def encode : Offset.Map Site Joint where
  toFun v i := if i.1 = i.2 then v i.1 else 0
  map_add' u v := by funext i;split <;> simp_all
  map_smul' c v := by funext i;split <;> simp_all

theorem entry (v : Site → ℂ) (i j : Site) :
    encode v (i,j) = if i=j then v i else 0 := rfl

theorem iso (v : Site → ℂ) : weight (encode v) = weight v := by
  simp [weight,Fintype.sum_prod_type,entry,apply_ite Complex.normSq]

theorem herm (r : ℝ) : SymmetricOp (totalLaw r) :=
  joined_sym _ _ (paint_sym _) (paint_sym _)

theorem value (r : ℝ) (v : Joint → ℂ) (i j : Site) :
    totalLaw r v (i,j) = (energy r i - energy r j : ℂ)*v (i,j) := by
  simp only [totalLaw,joined,LinearMap.coe_mk,AddHom.coe_mk,paint_at,Complex.ofReal_neg]
  ring

theorem stationary (r : ℝ) (v : Site → ℂ) : Eigen (totalLaw r) 0 (encode v) := by
  funext ⟨i,j⟩
  rw [value,entry]
  by_cases h : i=j
  · simp [h]
  simp [h]

def state (r β t : ℝ) := encode (source r β t)
def test (j : Bool) := Stationary.lift encode (projector j)

theorem fixed (r β t : ℝ) :
    Eigen (totalLaw r) 0 (state r β t) ∧ weight (state r β t) = 1 :=
  ⟨stationary _ _,(iso _).trans (source_weight ..)⟩

end ClockNetwork.ToneRead
