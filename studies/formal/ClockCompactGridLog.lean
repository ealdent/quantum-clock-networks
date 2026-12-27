import Formal.ClockCompactGridCost

/-!
Convert the power bounds to logarithms. The estimates are uniform in rank, number of levels and tolerance on the stated range.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CompactGrid
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

variable {L D : ℕ} {o z : Fin d} {w : Fin d → ℕ}

variable {X Y : I → Fin d}


open Real

def price (d r : ℕ) (η : ℝ) : ℝ := r*log (d:ℝ) + log (1/η)

theorem below (p : 6 ≤ r) (u : r^2 ≤ d) (a : 0 < η) (t : Supports d r η D) :
    price d r η < 5*log (D:ℝ) := by
  obtain ⟨b,A,B,l,g,_,z⟩ := t
  have f : 4*r ≤ d := le_trans (by nlinarith : 4*r ≤ r^2) u
  have q : r < d := by omega
  have y := SumCapacity.bits (by omega) q u l b g z
  have h : (1:ℝ)/η < D := (div_lt_iff₀ a).mpr (SumCapacity.tolerance (by omega) f l b g z)
  have e : d^r ≤ D^4 := by
    calc
      _ ≤ d^((r-3)*2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (d^(r-3))^2 := pow_mul ..
      _ ≤ (D^2)^2 := by gcongr
      _ = D^4 := (pow_mul D 2 2).symm
  have s : (0:ℝ) < d := by exact_mod_cast (Nat.zero_lt_of_lt q)
  have m := log_le_log (by positivity : (0:ℝ) < (d:ℝ)^r)
    (show (d:ℝ)^r ≤ (D:ℝ)^4 by exact_mod_cast e)
  rw [log_pow,log_pow] at m
  norm_num at m
  unfold price
  linarith only [m,log_lt_log (by positivity) h]

theorem above (q : 0 < d) (a : η ∈ Set.Ioc 0 1) (b : 0 < D)
    (h : (D:ℝ) ≤ (1/η+1)*((d:ℝ)^(2*r)+1)) :
    log (D:ℝ) ≤ log 4 + 2*price d r η := by
  obtain ⟨g,v⟩ := a
  have e : (1:ℝ) ≤ d := by exact_mod_cast q
  have s : (0:ℝ) < d := zero_lt_one.trans_le e
  have z : (1:ℝ) ≤ 1/η := (le_div_iff₀ g).mpr (by simpa)
  have l : (D:ℝ) ≤ 4*((1/η)^2 * ((d:ℝ)^r)^2) := by
    refine h.trans ?_
    rw [mul_comm 2 r,pow_mul]
    have w : (1:ℝ) ≤ ((d:ℝ)^r)^2 := one_le_pow₀ (one_le_pow₀ e)
    calc
      _ ≤ (2*(1/η)^2)*(2*((d:ℝ)^r)^2) := by gcongr <;> nlinarith
      _ = _ := by ring
  have j := log_le_log (by positivity) l
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow] at j
  unfold price
  push_cast at j
  linarith only [j]

end ClockNetwork.CompactGrid
