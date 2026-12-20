import Formal.ClockCyclicReadReadings

/-!
Interpolate between a uniform distribution and a distinguished Fourier mode. The squared mass varies continuously from 1/r to 1.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CyclicRead
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I]
variable {ρ σ : Mat Z} {F H : Z → ℝ} {m n d r : ℕ} {s t : ℝ} {i j : Z}
open BinarySign (mat op)
open ExchangeRead (shifted angle)
variable {A B : Mat Z} {T : Operator Z} {k l : Fin m}
open BandClock (Site band node atom localClock)
variable {P δ : ℝ} {x y : Site d} {w : Fin r → ℝ}


def base (r : ℕ) (x : ℝ) := (1-x)/(r:ℝ)
def bias (o i : Fin r) (x : ℝ) := base r x + if o = i then x else 0
def weights (o : Fin r) (x : ℝ) (i : Fin r) := bias o i x

theorem unit (o : Fin r) {x : ℝ} (a : 0 ≤ x) (b : x < 1) :
    Law (weights o x) ∧ ∀ i, 0 < weights o x i := by
  have p : 0 < r := o.pos
  have e (i : Fin r) : 0 < weights o x i :=
    add_pos_of_pos_of_nonneg (div_pos (sub_pos.mpr b) (Nat.cast_pos.mpr p))
      (ite_nonneg a le_rfl)
  refine ⟨⟨fun i => (e i).le,?_⟩,e⟩
  simp only [weights,bias,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq,mem_univ,if_true,base]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr p.ne'),sub_add_cancel]

theorem mass (o : Fin r) (x : ℝ) :
    squareMass (weights o x) = (1-x^2)/r + x^2 := by
  have p : 0 < r := o.pos
  have e (i : Fin r) : weights o x i ^ 2 =
      base r x ^2 + if o = i then 2*base r x*x+x^2 else 0 := by
    rw [weights,bias]
    split <;> ring
  simp only [squareMass,e,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq,mem_univ,if_true,base]
  field_simp
  ring

end ClockNetwork.CyclicRead
