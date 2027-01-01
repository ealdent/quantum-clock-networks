import SliceRodCalibrateInverse

/-! # A locally invertible calibration using independent amplitude and time derivatives -/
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
abbrev Developments := ℝ → ℝ → TorusAtlas.State
variable (β ρ) (w : Window us a) {Γ : Developments}

/-- First channel is the momentum autocorrelation, second the signed metric contrast. -/
def channels (Γ : Developments) (z : ℝ × ℝ) : ℝ × ℝ :=
  (kSignal β ρ w (Γ z.1) z.2, signal β ρ w (Γ z.1) z.2)

theorem channels_smooth (q : Segment us a T ε (Γ p))
    (hc : ContDiffAt ℝ 1 (Function.uncurry Γ) (p,0)) :
    ContDiffAt ℝ 1 (channels β ρ w Γ) (p,0) := by
  have hd : Ball s us.t (Function.uncurry Γ (p,0)) := (q.solution 0 (q.in_time q.zero)).1
  have hm := ((power_smooth hd).of_le (show 1 ≤ 2 by norm_num)).comp (p,0) hc
  have hx := ((cross_smooth hd).of_le (show 1 ≤ 2 by norm_num)).comp (p,0) hc
  exact (contDiffAt_const.mul (contDiffAt_const.mul hm)).prodMk
    (contDiffAt_const.mul (contDiffAt_const.mul (contDiffAt_const.mul hx)))

theorem launch_columns (q : Segment us a T ε (Γ p))
    (hc : ContDiffAt ℝ 1 (Function.uncurry Γ) (p,0))
    (hi : ∀ᶠ b in 𝓝 p, Γ b 0 = Stripe.data s H b) (hp : Stripe.SmallWave p) :
    let L := fderiv ℝ (channels β ρ w Γ) (p,0)
    L (1,0) = (kScale β ρ w * (2 * p),0) ∧ (L (0,1)).2 = slope β ρ w p := by
  have h := ((channels_smooth β ρ w q hc).differentiableAt (by norm_num)).hasFDerivAt
  have hbase : HasDerivAt (fun r : ℝ => (r, (0:ℝ))) (1,0) p :=
    (hasDerivAt_id' p).prodMk (hasDerivAt_const p 0)
  have htime : HasDerivAt (fun t : ℝ => (p,t)) (0,1) 0 :=
    (hasDerivAt_const (0:ℝ) p).prodMk (hasDerivAt_id' _)
  constructor
  · have he : (channels β ρ w Γ ∘ (fun r : ℝ => (r, (0:ℝ)))) =ᶠ[𝓝 p]
        fun r => (kScale β ρ w * r^2, (0:ℝ)) := by
      filter_upwards [hi] with r hr
      refine Prod.ext (kSignal_zero β ρ w hr) ?_
      change signal β ρ w (Γ r) 0 = 0
      rw [signal,hr,cross_zero,mul_zero,mul_zero,mul_zero]
    have hd : HasDerivAt (fun r : ℝ => kScale β ρ w * r^2) (kScale β ρ w * (2*p)) p := by
      simpa using (((hasDerivAt_id' p).pow 2).const_mul (kScale β ρ w))
    exact (h.comp_hasDerivAt p hbase).unique
      (he.hasDerivAt_iff.mpr (hd.prodMk (hasDerivAt_const p (0:ℝ))))
  · have hh := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
      (h.comp_hasDerivAt 0 htime)
    exact hh.unique (calibration β ρ w q hi.self_of_nhds hp).2

theorem launch_injective (q : Segment us a T ε (Γ p))
    (hc : ContDiffAt ℝ 1 (Function.uncurry Γ) (p,0))
    (hi : ∀ᶠ b in 𝓝 p, Γ b 0 = Stripe.data s H b)
    (hp : Stripe.SmallWave p) (hn : p ≠ 0) :
    Function.Injective (fderiv ℝ (channels β ρ w Γ) (p,0)) := by
  let L := fderiv ℝ (channels β ρ w Γ) (p,0)
  obtain ⟨h₁,h₂⟩ := launch_columns β ρ w q hc hi hp
  suffices h : LinearMap.ker L = ⊥ from
    (LinearMap.ker_eq_bot (f:=L.toLinearMap)).mp h
  refine LinearMap.ker_eq_bot'.mpr ?_
  rintro ⟨a,t⟩ he
  rw [show (a,t) = a • ((1,0):ℝ × ℝ) + t • ((0,1):ℝ × ℝ) by simp,
    map_add,map_smul,map_smul] at he
  have ht : t * slope β ρ w p = 0 := by
    have h₂' : (L (0,1)).2 = slope β ρ w p := h₂
    have h₁' : L (1,0) = (kScale β ρ w*(2*p),0) := h₁
    simpa only [Prod.snd_add,Prod.smul_snd,h₁',h₂',smul_eq_mul,mul_zero,zero_add]
      using congrArg Prod.snd he
  obtain rfl : t = 0 := (mul_eq_zero.mp ht).resolve_right (slope_pos β ρ w hn).ne'
  have ha : a * (kScale β ρ w * (2*p)) = 0 := by
    have h₁' : L (1,0) = (kScale β ρ w*(2*p),0) := h₁
    simpa [h₁'] using congrArg Prod.fst he
  obtain rfl : a = 0 := (mul_eq_zero.mp ha).resolve_right
    (mul_ne_zero (kScale_pos β ρ w).ne' (mul_ne_zero (by norm_num) hn))
  rfl

theorem decoder (q : Segment us a T ε (Γ p))
    (hc : ContDiffAt ℝ 1 (Function.uncurry Γ) (p,0))
    (hi : ∀ᶠ b in 𝓝 p, Γ b 0 = Stripe.data s H b)
    (hp : Stripe.SmallWave p) (hn : p ≠ 0) :
    ∃ D : ℝ × ℝ → ℝ × ℝ, ∃ K : ℝ≥0, LipschitzWith K D ∧
      ∀ᶠ z in 𝓝 (p,0), D (channels β ρ w Γ z) = z :=
  inverse_extend (channels_smooth β ρ w q hc) (launch_injective β ρ w q hc hi hp hn)

#print axioms channels_smooth
#print axioms launch_columns
#print axioms launch_injective
#print axioms decoder
end ADM.Slice.Rod.StripeClock
