import Formal.ClockSumCapacityBits

/-!
A second lower bound comes from calibration. A grid coarser than the allowed displacement forces the original integer ladder, which needs only two copies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SumCapacity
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

open FiniteLadder
attribute [-instance] Fintype.decidablePiFintype
variable {u : Fin d → Z} {D L : ℕ}


theorem same (p : 0 < D) (g : OnGrid A D) (a : Ladder A B η) (c : (D:ℝ)*η ≤ 1) :
    A = FlatClock.first d := by
  have u : (0:ℝ) < D := by exact_mod_cast p
  funext i
  obtain ⟨v,h⟩ := g i
  have y : |(v:ℝ) - ↑(D*i.val)| < 1 := by
    have e := (mul_lt_mul_of_pos_left (a.near i).1 u).trans_le c
    rwa [← abs_of_pos u,← abs_mul,mul_sub,h,FlatClock.first,
      ← Nat.cast_mul] at e
  have z : v = D*i.val := by
    obtain ⟨l,t⟩ := abs_lt.mp y
    have f : D*i.val < v+1 := by
      exact_mod_cast (show (↑(D*i.val):ℝ) < (v:ℝ)+1 by linarith)
    have k : v < D*i.val+1 := by
      exact_mod_cast (show (v:ℝ) < (↑(D*i.val):ℝ)+1 by linarith)
    omega
  rw [z,Nat.cast_mul] at h
  exact mul_left_cancel₀ u.ne' h

theorem tolerance (p : 1 < r) (q : 4*r ≤ d) (a : Ladder A B η)
    (b : 0 < D) (g : OnGrid A D)
    (z : ExactCost (ExchangeRead.localFreq A) (band d r) (r+1)) :
    1 < (D:ℝ)*η := by
  by_contra! c
  rw [same b g a c] at z
  have y := (z.1 2).mp (((BandDetune.regular (by omega : 0 < r) q).1 2).mpr le_rfl)
  omega

end ClockNetwork.SumCapacity
