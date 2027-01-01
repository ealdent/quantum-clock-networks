import LatticeAtlasHarmonics
import LatticeAtlasSolve
import LatticeAtlasCompare
import LatticeChartConstraints
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # A single simultaneous Banach-parameter Fourier family -/
noncomputable section
namespace ADM.Quantum.LatticeAtlas
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open LatticeChart
open scoped ContDiff
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open TensorForm (Index K vector amplitude)
open LatticeTT (pol)

abbrev Sequence := BoundedContinuousFunction Index ℝ
abbrev State := ℝ × Sequence × Sequence

def coefficient (x : Sequence) : Data := fun i => envelope i * x i

def altitude : State →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Sequence × Sequence)

def position (i : Index) : State →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ i).comp
    ((ContinuousLinearMap.fst ℝ Sequence Sequence).comp
      (ContinuousLinearMap.snd ℝ ℝ (Sequence × Sequence)))

def impulse (i : Index) : State →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ i).comp
    ((ContinuousLinearMap.snd ℝ Sequence Sequence).comp
      (ContinuousLinearMap.snd ℝ ℝ (Sequence × Sequence)))

theorem position_le (i : Index) : ‖position i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun d => ?_
  rw [one_mul]
  exact (d.2.1.norm_coe_le_norm i).trans ((norm_fst_le _).trans (norm_snd_le _))

theorem impulse_le (i : Index) : ‖impulse i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun d => ?_
  rw [one_mul]
  exact (d.2.2.norm_coe_le_norm i).trans ((norm_snd_le _).trans (norm_snd_le _))

def rawQ (h : Mat State) (t : ℝ) := base h t
def rawD (s c t : ℝ) := amount (Real.exp (-s)) c altitude t
def rawP (k : Mat State) (s t : ℝ) := prepare (Real.exp (-s)) altitude k t

/-- The frequency set and Fourier envelope are fixed before the perturbation.
The radius and all joint Fourier records are independent of the input. -/
structure Atlas (s c : ℝ) where
  t : ℝ
  M : ℝ
  D : ℝ
  h : Mat State
  k : Mat State
  Y : Mat State
  branch : c ≠ 0
  radius : 0 < t
  hsum : Represents (beam position) h
  ksum : Represents (beam impulse) k
  bounds : Patch (rawQ h t) (rawD s c t) (rawP k s t) (t • h) M D
  regular : Regular (linked (rawQ h t) (rawD s c t) (rawP k s t)) Y (2*M)
  solves : system (rawQ h t) (rawD s c t) (rawP k s t) Y = 0

theorem atlas_exists (s : ℝ) {c : ℝ} (hc : c ≠ 0) : Nonempty (Atlas s c) := by
  obtain ⟨h,eh,hh⟩ := (beam_budget _ position_le).realize
  obtain ⟨k,ek,hk⟩ := (beam_budget _ impulse_le).realize
  obtain ⟨t,M,D,Y,ht,hw,hr,he⟩ := solve_profile hh hk (Real.exp (-s)) c altitude
  exact ⟨⟨t,M,D,h,k,Y,hc,ht,eh,ek,hw,hr,he⟩⟩

#print axioms atlas_exists
end ADM.Quantum.LatticeAtlas
