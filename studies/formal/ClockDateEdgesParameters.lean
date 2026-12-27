import Formal.ClockDateEdgesOrbit

/-!
Use n ordinary energies and one special level. A signed parameter changes the special weight, while the sum of the squared deviations stays equal to its square for every n.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateEdges
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader (base Flat Legal)
open DateRisk (best)
open BandClock (band Site localClock)
variable {d n : ℕ} {x y u v w α β η : ℝ}
variable {D K W J : Mat Z} {F : Z → ℝ}

open Real

def swing (n : ℕ) (x : ℝ) := x * sqrt (1-1/((n:ℝ)+1))
def small (n : ℕ) (x : ℝ) := sqrt (1-swing n x / n)
def special (n : ℕ) (x : ℝ) := sqrt (1+swing n x)
def result (n : ℕ) (x : ℝ) := x^2 / (small n x + special n x)^2

theorem inside (p : 0 < n) (a : -1 ≤ x) (b : x < n) :
    -1 < swing n x ∧ swing n x < n := by
  have k : (0:ℝ) < n := by exact_mod_cast p
  have r : 0 < (1:ℝ)/((n:ℝ)+1) := by positivity
  have t : 1/((n:ℝ)+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let z := sqrt (1-1/((n:ℝ)+1))
  have u : 0 ≤ z := sqrt_nonneg _
  have w : z < 1 := by
    have e : z ^ 2 = 1-1/((n:ℝ)+1) := sq_sqrt (sub_nonneg.mpr t.le)
    nlinarith
  change -1 < x*z ∧ x*z < n
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right a u]
  · nlinarith [mul_le_mul_of_nonneg_right b.le u]

theorem weights (p : 0 < n) (a : -1 ≤ x) (b : x < n) :
    0 < small n x ∧ 0 < special n x ∧
    (small n x)^2 = 1-swing n x / n ∧
    (special n x)^2 = 1+swing n x := by
  obtain ⟨l,r⟩ := inside p a b
  have h : 0 < 1-swing n x / n :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr r)
  have g : 0 < 1+swing n x := by linarith
  exact ⟨sqrt_pos.mpr h,sqrt_pos.mpr g,sq_sqrt h.le,sq_sqrt g.le⟩

theorem amplitudes (p : 0 < n) (a : -1 ≤ x) (b : x < n) :
    Amplitudes (n+1) (small n x) (special n x) ∧
    0 < avg (n+1) (small n x) (special n x) := by
  obtain ⟨u,v,g,h⟩ := weights p a b
  refine ⟨⟨Nat.succ_pos _,u.le,v.le,?_⟩,?_⟩
  · rw [avg,g,h,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [avg,Nat.cast_add,Nat.cast_one]
  field_simp
  linarith [mul_pos (show 0 < (n:ℝ) by positivity) u]

theorem square_swing (p : 0 < n) (x : ℝ) :
    ((n:ℝ)+1) * (swing n x)^2 = n*x^2 := by
  have t : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  rw [swing,mul_pow,sq_sqrt (sub_nonneg.mpr t)]
  field_simp
  ring

end ClockNetwork.DateEdges
