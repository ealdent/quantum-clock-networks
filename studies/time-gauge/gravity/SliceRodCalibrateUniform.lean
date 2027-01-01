import SliceRodCalibrateRisk

/-! # One joint measurement schedule as Planck's constant tends to zero -/
noncomputable section
namespace ADM.Slice.Rod.StripeClock

open Quantum TorusSpace Filter Set
open scoped Topology Real ContDiff
open TorusAtlas (Atlas Gauge Ball weaken)
open TorusAtlas.Clip (Labels Window)
open NeutralPoint (Equivariant orbit_eval)
open AntiWick.Infinite (neutral AllMode)
open AntiWick.Infinite.Packet (Initialized Localized)
open Osgood (Detector Propagates packetState UniformZero)
open Osgood.Pair
open Motion.Moving (gain gain_pos gain_cap Segment Corresponds Speed LocalBounds)
open Real (exp)
open TorusAtlas

set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1100000
set_option maxRecDepth 4700

variable {s c a T ε H p : ℝ} {u : Atlas s c}
    {d : TorusAtlas.State} {γ : ℝ → TorusAtlas.State} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}
variable {us : Atlas s (-4*H)}

namespace Joint
open scoped NNReal
variable {w : Window u a} {F : ℝ → Detector} {α : ℝ → Labels}
  {ψ : ℝ → ↥neutral} {A B : Detector} {K : ℝ≥0} {D : ℝ × ℝ → ℝ × ℝ}

def step (h : ℝ) : ℝ := if 0 < h then h else 1

def grid (h : ℝ) : Mesh.Grid 1 (step h) :=
  Mesh.uniform zero_lt_one (by unfold step; split <;> first | assumption | norm_num)

theorem grid_size {h : ℝ} (hh : 0 < h) : (grid h).n = ⌊2/h⌋₊ + 1 := by
  rw [grid,Mesh.uniform_size,mul_one,step,if_pos hh]

/-- Finite binning of the two actual phase-space signals. One outcome yields
both estimates through a single time- and amplitude-independent table. -/
theorem uniform (q : Propagates T β ρ w F α ψ) (hA : A.cap ≤ 1) (hB : B.cap ≤ 1)
    (hc : Continuous A.value) (hc' : Continuous B.value) (hd : LipschitzWith K D)
    {truth : ℝ → ℝ × ℝ} (he : ∀ t, |t| ≤ T → D (A.value (α t),B.value (α t)) = truth t)
    (η : ℝ) (hη : 0 < η) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      risk (grid h) A B D (absFirst (truth t)) η h (packetState β ρ w ψ h t)) := by
  let r : ℝ := η / (2*((K:ℝ)+1))
  have hr : 0 < r := by unfold r; positivity
  have hs : (K:ℝ) * (2*r) < η := by
    have h₀ : r * (2*((K:ℝ)+1)) = η := div_mul_cancel₀ _ (by positivity)
    linarith only [h₀,hr]
  intro ε hε
  have hδ : 0 < ε * r^2 / 2 := by positivity
  have hg : ∀ᶠ h : ℝ in 𝓝[>] 0, step h ≤ r := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with h hh he
    rw [step,if_pos (show 0 < h from hh)]
    exact (show h < r from he).le
  filter_upwards [hg, variance_limit q A hc hA _ hδ,variance_limit q B hc' hB _ hδ]
    with h hh h₁ h₂ t ht
  rw [abs_of_nonneg (risk_nonneg _ _ _ _ _ _ _ _),← he t ht]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg r)
  apply (risk_bound (grid h) hA hB hd hr hh hs _ _ _).trans_lt
  have hx := (le_abs_self _).trans_lt (h₁ t ht)
  have hy := (le_abs_self _).trans_lt (h₂ t ht)
  dsimp only
  linarith only [hx,hy]

#print axioms grid_size
#print axioms uniform
end Joint
end ADM.Slice.Rod.StripeClock
