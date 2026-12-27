import Formal.ClockGridRadiusCriterion

/-!
The tolerance cutoff is strict. The least denominator advances immediately when the radius divided by the tolerance reaches an integer. Larger tolerances admit an explicit bracket.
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


def least (R : ℕ) (η : ℝ) := ⌊(R:ℝ)/η⌋₊ + 1

theorem rounding (b : 0 < η) : (R:ℝ) < D*η ↔ least R η ≤ D := by
  rw [← div_lt_iff₀ b,least,Nat.succ_le_iff,Nat.floor_lt (by positivity)]

theorem cutoff (p : 0 < r) (h : r < d) (t : Best d r R)
    (b : 0 < η) (a : 2*(r:ℝ)*η ≤ 1) :
    Supports d r η D ↔ least R η ≤ D :=
  (criterion p h t a).trans (rounding b)

theorem formula (p : 0 < r) (h : r < d) (t : Best d r R)
    (b : 0 < η) (a : 2*(r:ℝ)*η ≤ 1) : Least d r η (least R η) :=
  ⟨(cutoff p h t b a).mpr le_rfl,fun _ => (cutoff p h t b a).mp⟩

theorem universal (p : 0 < r) (h : r < d) :
    ∃ R, Best d r R ∧ ∀ η > (0:ℝ), 2*(r:ℝ)*η ≤ 1 →
      (Least d r η (least R η) ∧ ∀ D, Supports d r η D ↔ least R η ≤ D) := by
  obtain ⟨R,t⟩ := exists_best p h
  exact ⟨R,t,fun _ b a => ⟨formula p h t b a,fun _ => cutoff p h t b a⟩⟩

theorem bounds (p : 0 < r) (h : r < d) (t : Best d r R)
    (b : 0 < η) (g : Least d r η D) :
    least R η ≤ D ∧ D ≤ max (least R η) (2*r*R+1) :=
  ⟨(rounding b).mp (necessary p h t g.1),
    g.2 _ (sufficient p h t.1 (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
      ((rounding b).mpr (le_max_left _ _)))⟩

end ClockNetwork.GridRadius
