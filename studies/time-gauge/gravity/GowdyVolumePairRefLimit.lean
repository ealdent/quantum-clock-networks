import GowdyVolumePairRefBase

/-! # Common limits of the moving ground, ordinary and narrow speeds

A single preparation scale and subsequence work throughout the window.
Each speed has a positive lower secant bound on every compact interval.
-/
noncomputable section
namespace ADM.Gowdy.VolumePairRef
open Filter Set
open VolumeRotor (lattice)
open VolumeGraph (fixed Refines)
open VolumeMoving (physical physicalSplit)
open VolumePhase (μ)
open VolumeMovFloor (rate)
open VolumeTrial (cost)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

def LowerSlope (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
    c * (y-x) ≤ f y - f x

theorem LowerSlope.strict {f : ℝ → ℝ} (h : LowerSlope f) : StrictMono f := by
  intro a b hab
  obtain ⟨c,hc,he⟩ := h a b
  exact sub_pos.mp ((mul_pos hc (sub_pos.mpr hab)).trans_le
    (he a (left_mem_Icc.mpr hab.le) b (right_mem_Icc.mpr hab.le) hab.le))

structure Limit (N m : ℕ → ℕ) [∀ i, NeZero (N i)] [∀ i, NeZero (m i)]
    (δ η : ℕ → ℝ) (hbar H D R : ℝ) (φ : ℕ → ℕ) (g l u : ℝ → ℝ) : Prop where
  one_le_R : 1 ≤ R
  floor : VolumeMovFloor.Limit hbar
    (fun i => rate (N (φ i)) (m (φ i)) (δ (φ i)) (η (φ i)) hbar) g
  low : VolumeSmooth.Limit (cost hbar 0)
    (fun i => μ (physical (lattice (N (φ i)) (m (φ i)) (δ (φ i)) (η (φ i)) hbar))
      (VolumeTrial.state (N (φ i)) (m (φ i)) (δ (φ i)) (η (φ i)) hbar) (N (φ i):ℝ)) l
  high : VolumeSmooth.Limit (cost (R*hbar) 0)
    (fun i => μ (physical (lattice (N (φ i)) (m (φ i)) (δ (φ i)) (η (φ i)) hbar))
      (VolumeNarrow.state (N (φ i)) (m (φ i)) (δ (φ i)) (η (φ i)) hbar R) (N (φ i):ℝ)) u
  low_slope : LowerSlope l
  high_slope : LowerSlope u
  gap_all : ∀ {x y : ℝ}, x ≤ H → -H ≤ y → l x + D ≤ u y

variable {N m : ℕ → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (m i)]
  {δ η : ℕ → ℝ} {hbar H D R : ℝ} {φ ψ : ℕ → ℕ} {g l u : ℝ → ℝ}
local notation "A" => fun i => lattice (N i) (m i) (δ i) (η i) hbar
local notation "floors" => fun i => rate (N i) (m i) (δ i) (η i) hbar
local notation "trials" => fun i => VolumeTrial.state (N i) (m i) (δ i) (η i) hbar
local notation "tents" => fun r i => VolumeNarrow.state (N i) (m i) (δ i) (η i) hbar r
local notation "slow" => fun i => μ (physical (A i)) (trials i) (N i:ℝ)
local notation "fast" => fun r i => μ (physical (A i)) (tents r i) (N i:ℝ)

namespace Limit
variable (h : Limit N m δ η hbar H D R φ g l u)
include h

theorem along (hψ : StrictMono ψ) : Limit N m δ η hbar H D R (φ ∘ ψ) g l u :=
  ⟨h.one_le_R,h.floor.along hψ,h.low.along hψ,h.high.along hψ,
    h.low_slope,h.high_slope,h.gap_all⟩

theorem low_strict : StrictMono l := h.low_slope.strict

theorem high_strict : StrictMono u := h.high_slope.strict

theorem gap (t : ℝ) (ht : t ∈ Icc (-H) H) : l t + D ≤ u t :=
  h.gap_all ht.2 ht.1

theorem ground_le_low (t : ℝ) : g t ≤ l t :=
  state_bound (N:=N) (m:=m) (δ:=δ) (η:=η) (φ:=φ) trials
    (fun _ => VolumeTrial.state_norm _ _ _ _ _) h.floor h.low t

theorem ground_le_high (t : ℝ) : g t ≤ u t :=
  state_bound (N:=N) (m:=m) (δ:=δ) (η:=η) (φ:=φ) (tents R)
    (fun _ => VolumeNarrow.state_norm _ _ _ _ _ _) h.floor h.high t

theorem low_pos (t : ℝ) : 0 < l t := (h.floor.pos t).trans_le (h.ground_le_low t)

theorem high_pos (t : ℝ) : 0 < u t := (h.floor.pos t).trans_le (h.ground_le_high t)

end Limit

#print axioms LowerSlope
#print axioms LowerSlope.strict
#print axioms Limit
#print axioms Limit.one_le_R
#print axioms Limit.floor
#print axioms Limit.low
#print axioms Limit.high
#print axioms Limit.low_slope
#print axioms Limit.high_slope
#print axioms Limit.gap_all
#print axioms Limit.along
#print axioms Limit.low_strict
#print axioms Limit.high_strict
#print axioms Limit.gap
#print axioms Limit.ground_le_low
#print axioms Limit.ground_le_high
#print axioms Limit.low_pos
#print axioms Limit.high_pos
end ADM.Gowdy.VolumePairRef
