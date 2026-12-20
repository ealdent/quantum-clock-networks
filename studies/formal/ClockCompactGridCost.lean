import Formal.ClockCompactGridMesh

/-!
Choose the scale by the desired tolerance. This produces a valid reference mesh with denominator at most (one plus reciprocal tolerance) times (one plus d to twice the rank).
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


def Supports (d r : ℕ) (η : ℝ) (D : ℕ) :=
  0 < D ∧ ∃ A B : Fin d → ℝ, Ladder A B η ∧ FiniteLadder.OnGrid A D ∧
    FiniteLadder.OnGrid B D ∧ ExactCost (ExchangeRead.localFreq A) (band d r) (r+1)

theorem trial (p : 0 < r) (q : r < d) (c : 0 < K) (a : 1/(K:ℝ) ≤ η) :
    Supports d r η (size d r K) := by
  obtain ⟨A,B,h,v,e,z⟩ := construct (d:=d) (by omega) r c
  exact ⟨positive d r c,A,B,PhaseAccuracy.relax h a,v,e,FiniteLadder.cost p q h z⟩

theorem scale (a : 0 < η) : 0 < ⌈1/η⌉₊ ∧ 1/(⌈1/η⌉₊:ℝ) ≤ η := by
  have g := Nat.le_ceil (1/η)
  have b : (0:ℝ) < ⌈1/η⌉₊ := lt_of_lt_of_le (by positivity) g
  exact ⟨by exact_mod_cast b,(div_le_iff₀ b).mpr (by rw [mul_comm];exact (div_le_iff₀ a).mp g)⟩

theorem bounded (p : 0 < r) (q : r < d) (a : 0 < η) :
    ∃ D, Supports d r η D ∧ (D:ℝ) ≤ (1/η+1)*((d:ℝ)^(2*r)+1) := by
  obtain ⟨c,b⟩ := scale a
  refine ⟨_,trial p q c b,?_⟩
  simp only [size,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 1/η)).le (by positivity)

theorem minimum (p : 0 < r) (q : r < d) (a : 0 < η) :
    ∃ D, (Supports d r η D ∧ ∀ m, Supports d r η m → D ≤ m) ∧
      (D:ℝ) ≤ (1/η+1)*((d:ℝ)^(2*r)+1) := by
  obtain ⟨m,h,b⟩ := bounded p q a
  have e : ∃ n, Supports d r η n := ⟨m,h⟩
  exact ⟨Nat.find e,⟨Nat.find_spec e,fun _ => Nat.find_min' e⟩,
    le_trans (Nat.cast_le.mpr (Nat.find_min' e h)) b⟩

end ClockNetwork.CompactGrid
