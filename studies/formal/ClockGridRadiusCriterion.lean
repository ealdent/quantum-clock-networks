import Formal.ClockGridRadiusLadder

/-!
The minimum admissible integer radius is independent of the tolerance. It is necessary on every grid and sufficient as soon as neighboring sums cannot merge.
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


def Best (d r R : ℕ) := Feasible d r R ∧ ∀ m, Feasible d r m → R ≤ m

theorem exists_best (p : 0 < r) (h : r < d) : ∃ R, Best d r R := by
  obtain ⟨_,g,_⟩ := CompactGrid.bounded p h one_pos
  obtain ⟨R,e,_⟩ := extract p h g
  have t : ∃ m, Feasible d r m := ⟨R,e⟩
  exact ⟨Nat.find t,Nat.find_spec t,fun _ => Nat.find_min' t⟩

theorem necessary (p : 0 < r) (h : r < d) (t : Best d r R) (z : Supports d r η D) :
    (R:ℝ) < D*η := by
  obtain ⟨m,u,a⟩ := extract p h z
  exact lt_of_le_of_lt (Nat.cast_le.mpr (t.2 _ u)) a

theorem sufficient (p : 0 < r) (h : r < d) (b : Feasible d r R)
    (m : 2*r*R < D) (u : (R:ℝ) < D*η) : Supports d r η D := by
  obtain ⟨v,e,q,g⟩ := b
  have k : 2*R < D := lt_of_le_of_lt (Nat.mul_le_mul_right R (by omega)) m
  have y : 0 < D := by omega
  have l := ladder (by omega : 0 < d) e q k u
  have a := mesh y l
  exact ⟨y,_,_,l,a,CompactGrid.partner l a,works p h l q m g⟩

theorem narrow (p : 0 < r) (u : (R:ℝ) < D*η) (a : 2*(r:ℝ)*η ≤ 1) :
    2*r*R < D := by
  have e := mul_lt_mul_of_pos_left u (by positivity : (0:ℝ) < 2*r)
  have b := mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ D)
  exact_mod_cast (show 2*(r:ℝ)*R < D by linarith only [e,b])

theorem criterion (p : 0 < r) (h : r < d) (t : Best d r R) (a : 2*(r:ℝ)*η ≤ 1) :
    Supports d r η D ↔ (R:ℝ) < D*η :=
  ⟨necessary p h t,fun u => sufficient p h t.1 (narrow p u a) u⟩

end ClockNetwork.GridRadius
