import Formal.ClockBandDetuneAffine

/-!
Restoring the ladder endpoints changes the deviation
by at most the original width error. The combined
displacement is smaller than twice the initial tolerance.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandDetune
open Readout Resonance Register Offset Apparatus Grouped

open PhaseDrift BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}


theorem repair {x y w m : ℝ} (p : 0 < w) (a : y ∈ Set.Icc 0 w)
    (u : |y-x| < β) (v : |w-m| < β) : |y*(m/w)-x| < 2*β := by
  have b : |y/w| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg a.1 p.le)]
    exact (div_le_one p).mpr a.2
  have e : y*(m/w)-x = (y-x) + y/w*(m-w) := by field_simp;ring
  rw [e]
  refine lt_of_le_of_lt (abs_add_le ..) ?_
  rw [abs_mul,abs_sub_comm m w]
  have t := mul_le_of_le_one_left (abs_nonneg (w-m)) b
  linarith

theorem increasing (u : ∀ i, (i.val:ℝ) < G i ∧ G i < (i.val:ℝ) + β)
    (h : β ≤ 1) : StrictMono G := by
  intro i j a
  have b : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from a)
  linarith only [(u i).2,(u j).1,b,h]

theorem restored {o l : Fin d} (b : o.val = 0)
    (u : ∀ i, (i.val:ℝ) < G i ∧ G i < (i.val:ℝ) + β)
    (g : StrictMono G) (p : o < l) {i : Fin d} (a : i ∈ Set.Icc o l) :
    |normalized G o l i - (i.val:ℝ)| < 2*β := by
  have c := u o
  rw [b,Nat.cast_zero,zero_add] at c
  have e (j : Fin d) : |G j-G o-j.val| < β := by
    rw [abs_lt]
    constructor <;> linarith only [u j,c]
  exact repair (sub_pos.mpr (g p))
    ⟨sub_nonneg.mpr (g.monotone a.1),sub_le_sub_right (g.monotone a.2) _⟩ (e i) (e l)

end ClockNetwork.BandDetune
