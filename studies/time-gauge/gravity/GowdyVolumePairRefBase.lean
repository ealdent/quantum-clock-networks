import GowdyVolumeMovFloor
import GowdyVolumeNarrow
import GowdyVolumeForce
import GowdyVolumeSmooth

/-! # Two preparations on one refining family of physical rotors

The maximal subtraction is bounded by the speed of every transported
unit vector. A single high initial speed separates the two preparations
even when the low and high speeds are compared at different times.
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

section Finite

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η : ℝ} (hbar : ℝ)
local notation "B" => lattice N m δ η hbar

theorem rate_le_μ (v : fixed B) (hv : ‖v‖ = 1) (t : ℝ) :
    rate N m δ η hbar t ≤ μ (physical B) v (N:ℝ) t := by
  have h := (VolumeMovFloor.rotorCut N m δ η hbar).le t
    (VolumeProp.U (physical B) (N:ℝ) 0 t v)
  rw [LinearIsometryEquiv.norm_map,hv,one_pow,mul_one] at h
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem trial_upper (N m : ℕ) [NeZero N] [NeZero m] (hδ : 0 < δ) (hη : 0 < η) :
    μ (physical (lattice N m δ η hbar)) (VolumeTrial.state N m δ η hbar) (N:ℝ) 0 ≤
      cost hbar 0 := by
  rw [μ,VolumeProp.self,← VolumeMoving.cost_zero hbar]
  exact (div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos N)))).mpr
    (VolumeMoving.state_bound N m hbar 0 hδ hη)
end Finite

theorem separate {l u : ℝ → ℝ} {L U H D : ℝ}
    (hl : VolumeSmooth.Controlled L l) (hu : VolumeSmooth.Controlled U u)
    (hH : 0 < H)
    (h : Real.exp (2*H) * (Real.exp (2*H) * L + D) ≤ u 0)
    {x y : ℝ} (hx : x ≤ H) (hy : -H ≤ y) :
    l x + D ≤ u y := by
  have hl' := hl.upper H
  rw [max_eq_left hH.le] at hl'
  have hu' := hu.growth (neg_nonpos.mpr hH.le)
  rw [zero_sub,neg_neg] at hu'
  exact (add_le_add_right ((hl.mono hx).trans hl') D).trans
    ((le_of_mul_le_mul_left (h.trans hu') (Real.exp_pos _)).trans (hu.mono hy))

variable {N m : ℕ → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (m i)]
  {δ η : ℕ → ℝ} {hbar H D R : ℝ} {φ ψ : ℕ → ℕ} {g l u : ℝ → ℝ}
local notation "A" => fun i => lattice (N i) (m i) (δ i) (η i) hbar
local notation "floors" => fun i => rate (N i) (m i) (δ i) (η i) hbar
local notation "trials" => fun i => VolumeTrial.state (N i) (m i) (δ i) (η i) hbar
local notation "tents" => fun r i => VolumeNarrow.state (N i) (m i) (δ i) (η i) hbar r
local notation "slow" => fun i => μ (physical (A i)) (trials i) (N i:ℝ)
local notation "fast" => fun r i => μ (physical (A i)) (tents r i) (N i:ℝ)

theorem state_bound (v : ∀ i, fixed (A i)) (hv : ∀ i, ‖v i‖ = 1)
    (hg : VolumeMovFloor.Limit hbar (floors ∘ φ) g)
    (hl : VolumeSmooth.Limit D (fun i => μ (physical (A (φ i))) (v (φ i)) (N (φ i):ℝ)) l)
    (t : ℝ) : g t ≤ l t :=
  le_of_tendsto_of_tendsto (hg.pointwise t) (hl.pointwise t)
    (Eventually.of_forall fun i => rate_le_μ hbar _ (hv (φ i)) t)

theorem state_slope (v : ∀ i, fixed (A i)) (hv : ∀ i, ‖v i‖ = 1)
    (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0)) (hφ : StrictMono φ)
    (hl : VolumeSmooth.Limit D (fun i => μ (physical (A (φ i))) (v (φ i)) (N (φ i):ℝ)) l)
    (a b : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → c * (y-x) ≤ l y - l x := by
  letI : ∀ i, NeZero ((N ∘ φ) i) := fun i => inferInstanceAs (NeZero (N (φ i)))
  letI : ∀ i, NeZero ((m ∘ φ) i) := fun i => inferInstanceAs (NeZero (m (φ i)))
  exact VolumeForce.limit_slope (η ∘ φ) (fun i => v (φ i)) (VolumeFloor.refines_comp hr hφ)
    (Eventually.of_forall fun i => hv (φ i)) hl.pointwise a b

#print axioms rate_le_μ
#print axioms trial_upper
#print axioms separate
#print axioms state_bound
#print axioms state_slope
end ADM.Gowdy.VolumePairRef
