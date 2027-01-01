import GowdyVolumeUnitaryFull
import GowdyVolumeGraphRotor

/-! # All two-component data occur on the positive two-field rotor -/
noncomputable section
namespace ADM.Gowdy.VolumeUnitary
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F) {x z : Kin E} {R : ℝ}

open VolumeRotor VolumeGraph
variable {N m : ℕ} [NeZero N] [NeZero m] (δ η hbar : ℝ)
local notation "L" => lattice N m δ η hbar

theorem kernel_zero (A : Model E) (b : ℝ)
    (hp : ∀ {x : E}, x ≠ 0 → 0 < (⟪x,A.C b x⟫_ℂ).re)
    (x : E) (hx : A.C b x = 0) : x = 0 := by
  by_contra hn
  have ht := hp hn
  rw [hx,inner_zero_right,Complex.zero_re] at ht
  exact lt_irrefl _ ht

theorem rotor_kernel (hN : 2 ≤ N) (hm : 3 ≤ m) (hδ : δ ≠ 0) (hh : hbar ≠ 0)
    (b : ℝ) (x : fixed L) (hx : (physical L).C b x = 0) : x = 0 :=
  kernel_zero (physical L) b (fun {_} hn => rotor_physical_positive δ η hbar b hN hm hδ hh hn) x hx

/-- At each of these finite regulators *every* L² pair gives unique history data. -/
theorem rotor_bijective (hN : 2 ≤ N) (hm : 3 ≤ m) (hδ : δ ≠ 0) (hh : hbar ≠ 0)
    (c : ℝ) : Function.Bijective (chart (canonical (physical L)) c) :=
  ⟨(chart _ _).injective, (full (physical L)
    (Eventually.of_forall (rotor_kernel δ η hbar hN hm hδ hh)) c).surjective⟩

#print axioms kernel_zero
#print axioms rotor_kernel
#print axioms rotor_bijective

end ADM.Gowdy.VolumeUnitary
