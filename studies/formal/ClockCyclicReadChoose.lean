import Formal.ClockCyclicReadWeights

/-!
Every real purity strictly between zero and one is attainable with strictly positive weights. Purity one uses a single mode.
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


theorem interpolate (o : Fin r) (a : (1:ℝ) < r) (l : 1 ≤ (r:ℝ)*P) (u : P < 1) :
    ∃ w : Fin r → ℝ, Law w ∧ (∀ i, 0 < w i) ∧ squareMass w = P := by
  let x := ((r:ℝ)*P-1)/(r-1:ℝ)
  have h := sub_pos.mpr a
  have p : 0 < (r:ℝ) := zero_lt_one.trans a
  have g : 0 ≤ x := div_nonneg (sub_nonneg.mpr l) h.le
  have k : x < 1 := (div_lt_one h).mpr (by linarith only [mul_lt_mul_of_pos_left u p])
  have b : √x < 1 := (sqrt_lt' zero_lt_one).mpr (by simpa using k)
  obtain ⟨y,z⟩ := unit o (sqrt_nonneg x) b
  refine ⟨_,y,z,?_⟩
  rw [mass,sq_sqrt g]
  unfold x
  field_simp
  ring

theorem choose (a : 0 < P) (b : P ≤ 1) :
    ∃ r : ℕ, 0 < r ∧ ∃ w : Fin r → ℝ, Law w ∧ (∀ i, 0 < w i) ∧ squareMass w = P := by
  rcases b.eq_or_lt with e|e
  · exact ⟨1,by decide,fun _ => 1,by simp [Law],fun _ => zero_lt_one,by simp [squareMass,e]⟩
  obtain ⟨r,u⟩ := exists_nat_gt (1/P)
  have t : (1:ℝ) < r := lt_trans ((one_lt_div a).mpr e) u
  have h : 0 < r := by exact_mod_cast (zero_lt_one.trans t)
  exact ⟨r,h,interpolate ⟨0,h⟩ t ((div_lt_iff₀ a).mp u).le e⟩

end ClockNetwork.CyclicRead
