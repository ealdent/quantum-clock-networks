import Formal.ClockGridRadiusResult

/-!
A finite search for the radius suffices. The lower bound uses only integer quantities, so it also handles boundary values of the tolerance.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.GridRadius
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

open CompactGrid (Supports Least)
open FiniteLadder (OnGrid)
open SumCapacity (Can)
variable {v : Fin d → ℤ} {R : ℕ}

variable {S : Finset (Fin r → Site d)}


theorem ceiling (p : 0 < r) (h : r < d) (t : Best d r R) : R ≤ d^(2*r) := by
  have m := necessary p h t (CompactGrid.trial p h one_pos le_rfl)
  norm_num [CompactGrid.size] at m
  exact Nat.le_of_lt_succ (by exact_mod_cast m)

theorem integer_bound (p : 0 < r) (h : r < d) (e : Feasible d r R) :
    d^r ≤ r^r * ((r*(d-1)+1)*(r*(2*R)+1)) := by
  let D := 2*r*R+1
  let η := ((R:ℝ)+1/2)/D
  have y : 0 < D := Nat.succ_pos _
  have l : (D:ℝ)*η = (R:ℝ)+1/2 := mul_div_cancel₀ _ (by positivity)
  have a : (R:ℝ) < D*η := by rw [l];linarith
  obtain ⟨b,A,B,g,u,_,z⟩ := sufficient p h e (Nat.lt_succ_self _) a
  have m := SumCapacity.precision p h g b u z
  have k : ⌊(D:ℝ)*η⌋₊ = R := Nat.floor_eq_iff (le_trans (Nat.cast_nonneg R) a.le) |>.mpr
    ⟨a.le,by rw [l];linarith⟩
  rwa [k] at m

theorem lower48 (g : Supports 48 3 η D) : 5 < (D:ℝ)*η := by
  obtain ⟨R,u,b⟩ := extract (by decide) (by decide) g
  have m := integer_bound (by decide) (by decide) u
  norm_num at m
  have e : 5 ≤ R := by omega
  exact lt_of_le_of_lt (by exact_mod_cast e) b

theorem fine48 (g : Supports 48 3 (1/1000) D) : 5001 ≤ D := by
  have m : (5000:ℝ) < D := by linarith only [lower48 g]
  exact Nat.succ_le_of_lt (by exact_mod_cast m)

end ClockNetwork.GridRadius
