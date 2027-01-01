import GowdyArealReductionModes

/-! # The actual canonical flow intertwines all normalized oscillator transfers -/
noncomputable section
namespace ADM.Gowdy.ArealReduction
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open MeasureTheory Real
open scoped Interval Topology
open ArealCanonical (Q P E boundary)
open ArealForm (u)

open Cauchy
variable {d : Data} {s c L ε : ℝ} {φ γ : Field}

variable {R : ℝ}

open Set
variable {x y : Chart} {ψ η : Field} {S T : ℝ}

open Weyl UV

theorem same_wave (h : Realizes ε L R x φ γ) (k : Realizes ε L S y φ γ)
    (hL : 0 < L) (hR : 0 < R) (hS : 0 < S) :
    original ε L S y.data =
      (original ε L R x.data).flow (div_pos hR hL) (div_pos hS hL) := by
  obtain ⟨hp,hz⟩ := h.dev.necessary (div_pos hR hL)
  exact k.dev.trace.eq (Data.flow_trace _ _ _) (div_pos hS hL)
    (h.dev.unique (Data.develop hp hz (div_pos hR hL) _) (div_pos hR hL)).1

def step (ε : ℝ) (hL : 0 < L) (hR : 0 < R) (hS : 0 < S) (i : ℕ) :=
  oriented ε (Fock.transfer ⟨R/L,div_pos hR hL⟩ ⟨S/L,div_pos hS hL⟩ i)

theorem evolution (h : Realizes ε L R x φ γ) (k : Realizes ε L S y φ γ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (hS : 0 < S) (i : ℕ) :
    oscillators y.data i = Label.transfer (step ε hL hR hS i) (oscillators x.data i) := by
  have a := normalized_read h.dev.trace hL hR ε i
  have b := normalized_read k.dev.trace hL hS ε i
  rw [(invert hε hL hR _).2] at a
  rw [(invert hε hL hS _).2, same_wave h k hL hR hS] at b
  rw [b,ArealLabel.read_flow (h.dev.necessary (div_pos hR hL)).1,convert_transfer hε,a]
  rfl

theorem flow_modes (hε : ε^2 = 1) (hR : 0 < R) (hS : 0 < S) (x : Phase) (i : ℕ) :
    oscillators (flow hε hR hS x).val.data i =
      Label.transfer (step ε (exp_pos x.val.ell) hR hS i) (oscillators x.val.data i) := by
  obtain ⟨φ,γ,h⟩ := realized x hε hR
  exact evolution h (runs hε hR hS x h) hε (exp_pos _) hR hS i

theorem det_step (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (hS : 0 < S) (i : ℕ) :
    (step ε hL hR hS i).det = 1 := by
  let M := Fock.transfer ⟨R/L,div_pos hR hL⟩ ⟨S/L,div_pos hS hL⟩ i
  calc
    _ = M.det := by
      change (oriented ε M).det = _
      simp only [oriented,Step.det]
      linear_combination -(M.b*M.c) * hε
    _ = 1 := Fock.determinant _ _ _

#print axioms same_wave
#print axioms evolution
#print axioms flow_modes
#print axioms det_step

end ADM.Gowdy.ArealReduction
