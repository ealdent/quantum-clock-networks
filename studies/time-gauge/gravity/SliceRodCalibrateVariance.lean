import SliceRodCalibrateJoint

/-! # Joint Husimi concentration from the propagated single-symbol limits -/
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

open MeasureTheory
open AntiWick.Infinite (analyze law diagonal_integrable resolution_sq)
open AntiWick.Infinite.Packet (husimi)
open Osgood (expect_centered husimi_expect)

def square (A : Detector) : Detector where
  value z := (A.value z)^2
  measurable := A.measurable.pow_const 2
  cap := A.cap^2
  bounded z := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (A.bounded z) _
  invariant j t z := congrArg (· ^ 2) (A.invariant j t z)

def variance (A : Detector) (h : ℝ) (x : ↥neutral) (r : ℝ) : ℝ :=
  ∫ z, (A.value (Real.sqrt h • z) - r)^2 * ‖analyze AllMode x.val z‖^2 ∂law AllMode

theorem variance_integrable (A : Detector) (h : ℝ) (x : ↥neutral) (r : ℝ) :
    Integrable (fun z => (A.value (Real.sqrt h • z) - r)^2 *
      ‖analyze AllMode x.val z‖^2) (law AllMode) := by
  let D := A.dilate (Real.sqrt h)
  refine diagonal_integrable (fun z => (D.value z - r)^2)
    ((D.measurable.sub measurable_const).pow_const 2) (C:=(D.cap+|r|)^2) ?_ x.val
  intro z
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (D.bounded z) le_rfl)) _

theorem variance_eq (A : Detector) (h : ℝ) (x : ↥neutral) (hx : ‖x‖ = 1) (r : ℝ) :
    variance A h x r = (husimi x h (square A).value - r^2) -
      2*r*(husimi x h A.value - r) := by
  have hf (B : Detector) : Integrable (fun z =>
      B.value (Real.sqrt h • z) * ‖analyze AllMode x.val z‖^2) (law AllMode) :=
    diagonal_integrable (B.dilate (Real.sqrt h)).value (B.dilate (Real.sqrt h)).measurable
      (B.dilate (Real.sqrt h)).bounded _
  have hn := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (analyze AllMode x.val))).mp (Lp.memLp _)
  have hsub : Integrable (fun z => (square A).value (Real.sqrt h • z) *
      ‖analyze AllMode x.val z‖^2 - 2*r*(A.value (Real.sqrt h • z) *
        ‖analyze AllMode x.val z‖^2)) (law AllMode) :=
    (hf (square A)).sub ((hf A).const_mul (2*r))
  calc
    _ = husimi x h (square A).value - 2*r*husimi x h A.value + r^2*‖x.val‖^2 := by
      unfold variance husimi
      rw [← resolution_sq,← integral_const_mul,← integral_const_mul,
        ← integral_sub (hf (square A)) ((hf A).const_mul _),
        ← integral_add hsub (hn.const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only [square]
      ring
    _ = _ := by rw [Submodule.norm_coe,hx]; ring

variable {w : Window u a} {F : ℝ → Detector} {α : ℝ → Labels}
  {ψ : ℝ → ↥neutral}

theorem mean_limit (q : Propagates T β ρ w F α ψ) (A : Detector) (hc : Continuous A.value) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      husimi (packetState β ρ w ψ h t) h A.value - A.value (α t)) := by
  intro ε he
  filter_upwards [q.2.2.2.1 A hc ε he,self_mem_nhdsWithin] with h hu hh t ht
  rw [← husimi_expect]
  exact (expect_centered _ (q.1 h hh t) _).trans_lt ((le_abs_self _).trans_lt (hu t ht))

theorem variance_limit (q : Propagates T β ρ w F α ψ) (A : Detector)
    (hc : Continuous A.value) (hb : A.cap ≤ 1) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      variance A h (packetState β ρ w ψ h t) (A.value (α t))) := by
  intro ε he
  have h₁ := mean_limit q A hc (ε/3) (by positivity)
  have h₂ := mean_limit q (square A) (hc.pow 2) (ε/3) (by positivity)
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with h hA hB hh t ht
  specialize hA t ht
  specialize hB t ht
  rw [variance_eq _ _ _ (q.1 h hh t)]
  apply (abs_sub _ _).trans_lt
  rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine (add_lt_add hB (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (show 2 * |A.value (α t)| ≤ 2 by linarith [(A.bounded (α t)).trans hb])
      hA (abs_nonneg _) (by norm_num))).trans_le ?_
  linarith

#print axioms variance_eq
#print axioms variance_limit
end Joint
end ADM.Slice.Rod.StripeClock
