import SliceRodCalibratePower

/-! # From an invertible derivative to a globally Lipschitz decoder -/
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

open scoped NNReal

/-- A local inverse extended separately in the two real output coordinates.
Outside the calibrated data set the Lipschitz bound remains valid. -/
theorem inverse_extend {f : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hc : ContDiffAt ℝ 1 f z) (hi : Function.Injective (fderiv ℝ f z)) :
    ∃ D : ℝ × ℝ → ℝ × ℝ, ∃ K : ℝ≥0, LipschitzWith K D ∧
      ∀ᶠ q in 𝓝 z, D (f q) = q := by
  have hs : Function.Surjective (fderiv ℝ f z) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ f z).toLinearMap)).mp hi
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.ofBijective (fderiv ℝ f z)
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  have hd : HasStrictFDerivAt f (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) z := hc.hasStrictFDerivAt le_rfl
  let c : ℝ≥0 := ‖(L.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ)‖₊⁻¹
  have hpos : 0 < c := inv_pos.mpr L.nnnorm_symm_pos
  obtain ⟨S,hS,hf⟩ := hd.approximates_deriv_on_nhds (c := c/2) (Or.inr (by positivity))
  let K := (c - c/2)⁻¹
  have ha : AntilipschitzWith K (S.restrict f) :=
    hf.antilipschitz (Or.inr (NNReal.half_lt_self hpos.ne'))
  letI : Nonempty S := ⟨⟨z,mem_of_mem_nhds hS⟩⟩
  let D := Function.invFun (S.restrict f)
  have hD : Function.LeftInverse D (S.restrict f) := Function.leftInverse_invFun ha.injective
  have hmin (x y : ℝ × ℝ) (hx : x ∈ range (S.restrict f)) (hy : y ∈ range (S.restrict f)) :
      dist (D x).val (D y).val ≤ (K:ℝ) * dist x y := by
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    rw [hD x,hD y]
    exact ha.le_mul_dist x y
  have h₁ : LipschitzOnWith K (fun x => (D x).val.1) (range (S.restrict f)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hh := hmin x y hx hy
    rw [Prod.dist_eq] at hh
    exact (le_max_left _ _).trans hh
  have h₂ : LipschitzOnWith K (fun x => (D x).val.2) (range (S.restrict f)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hh := hmin x y hx hy
    rw [Prod.dist_eq] at hh
    exact (le_max_right _ _).trans hh
  obtain ⟨a,ha,ha'⟩ := h₁.extend_real
  obtain ⟨b,hb,hb'⟩ := h₂.extend_real
  refine ⟨fun y => (a y,b y),K,LipschitzWith.of_dist_le_mul fun x y => ?_,?_⟩
  · rw [Prod.dist_eq]
    exact max_le (ha.dist_le_mul x y) (hb.dist_le_mul x y)
  filter_upwards [hS] with q hq
  let x : S := ⟨q,hq⟩
  have hm : f q ∈ range (S.restrict f) := ⟨x,rfl⟩
  have he : D (f q) = x := hD x
  exact Prod.ext ((ha' hm).symm.trans (congrArg (fun r : S => r.val.1) he))
    ((hb' hm).symm.trans (congrArg (fun r : S => r.val.2) he))

#print axioms inverse_extend
end ADM.Slice.Rod.StripeClock
