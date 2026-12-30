import TorusMovingSignalBase

/-! # A finite, signed helix readout on all labels with no singular denominator -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter TorusSpace TorusAtlas.Helix
open scoped Topology
open TorusAtlas.Clip (slots Slots rawQ rawP spin rawQ_cont rawP_cont)
open AntiWick.Infinite.Packet (Labels)
open AntiWick.Infinite.Packet.Chart (canonical rawQ_canonical rawP_canonical)
open AntiWick.Infinite.Shell (rotated turnQ turnP)
open LatticeCharge (idx)
open LatticeAtlas (coefficient envelope_pos)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

namespace Signal
variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) {p : ℝ}

def ratio (p : ℝ) (X Y : Slots) : ℝ :=
  (p * correlate X Y) / max (p^2 * weight / 2) (Real.sqrt (p^2 * weight * correlate Y Y))

def value (p : ℝ) (z : Labels) : ℝ :=
  max (-1) (min 1 (ratio p (rawQ β ρ 1 z) (rawP β ρ 1 z)))

theorem bound (p : ℝ) (z : Labels) : |value β ρ p z| ≤ 1 := by
  rw [value,abs_le]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem cont (hp : p ≠ 0) : Continuous (value β ρ p) := by
  have hq : Continuous (fun z : Labels => rawQ β ρ 1 z) :=
    (rawQ_cont β ρ).comp (continuous_const.prodMk continuous_id)
  have hm : Continuous (fun z : Labels => rawP β ρ 1 z) :=
    (rawP_cont β ρ).comp (continuous_const.prodMk continuous_id)
  have hxy : Continuous (fun z : Labels => correlate (rawQ β ρ 1 z) (rawP β ρ 1 z)) :=
    correlate_cont.comp (hq.prodMk hm)
  have hyy : Continuous (fun z : Labels => correlate (rawP β ρ 1 z) (rawP β ρ 1 z)) :=
    correlate_cont.comp (hm.prodMk hm)
  have hw : 0 < p^2 * weight / 2 := half_pos (mul_pos (sq_pos_of_ne_zero hp) weight_pos)
  exact continuous_const.max (continuous_const.min ((continuous_const.mul hxy).div
    (continuous_const.max (Real.continuous_sqrt.comp (continuous_const.mul hyy)))
    (fun _ => (hw.trans_le (le_max_left _ _)).ne')))

theorem invariant (p : ℝ) (j : I) :
    AntiWick.Invariant (AntiWick.Infinite.component j) (value β ρ p) := by
  intro t z
  simp only [value,ratio,turnQ,turnP,correlate_rotated]

theorem read_ratio {x y : TorusAtlas.Helix.Plane} (hy : p^2 / 2 < p*y.2) :
    ratio p (slots (put x)) (slots (put y)) = x.2 := by
  have hb : p^2 * weight / 2 < p*y.2*weight := by
    rw [mul_div_right_comm]
    exact mul_lt_mul_of_pos_right hy weight_pos
  have hpos := (div_nonneg (mul_nonneg (sq_nonneg p) weight_pos.le) (by norm_num)).trans_lt hb
  rw [ratio,correlate_put,correlate_put,
    show p^2 * weight * (y.2*y.2*weight) = (p*y.2*weight)^2 by ring,
    Real.sqrt_sq hpos.le,max_eq_right hb.le,div_eq_iff hpos.ne']
  ring

theorem calibrated {y : Params} (hy : p^2 / 2 < p*y.2.2.2) (hx : |amplitude y| ≤ 1) :
    value β ρ p (canonical β ρ (put y.2.1) (put y.2.2)) = amplitude y := by
  rw [value,rawQ_canonical,rawP_canonical,read_ratio hy]
  rw [abs_le] at hx
  change max (-1) (min 1 (amplitude y)) = amplitude y
  rw [min_eq_right hx.2,max_eq_right hx.1]

#print axioms bound
#print axioms cont
#print axioms invariant
#print axioms calibrated

end Signal

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) {p : ℝ} (hp : p ≠ 0)

/-- Only the two polarizations of the fundamental helix ray enter the detector.
The sign of the initial momentum calibrates which branch reads positively. -/
def signal : Osgood.Detector where
  value := Signal.value β ρ p
  measurable := (Signal.cont β ρ hp).measurable
  cap := 1
  bounded := Signal.bound β ρ p
  invariant := Signal.invariant β ρ p

theorem signal_cap : (signal β ρ hp).cap = 1 := rfl

theorem signal_continuous : Continuous (signal β ρ hp).value := Signal.cont β ρ hp

theorem signal_bound (z : Labels) : |(signal β ρ hp).value z| ≤ 1 :=
  (signal β ρ hp).bounded z

theorem signal_at (s : ℝ) :
    ∀ᶠ y in 𝓝 (kick s p),
      (signal β ρ hp).value (canonical β ρ (put y.2.1) (put y.2.2)) = amplitude y := by
  have h₁ : Continuous (fun y : Params => p*y.2.2.2) := by fun_prop
  have h₂ : Continuous (fun y : Params => |amplitude y|) := by unfold amplitude; fun_prop
  have h₃ : p^2/2 < p*(kick s p).2.2.2 := by
    change p^2/2 < p*p
    nlinarith [sq_pos_of_ne_zero hp]
  have h₄ : |amplitude (kick s p)| < 1 := by rw [amplitude_kick,abs_zero]; exact zero_lt_one
  filter_upwards [h₁.continuousAt.eventually (lt_mem_nhds h₃),
    h₂.continuousAt.eventually (gt_mem_nhds h₄)] with y hy hx
  exact Signal.calibrated β ρ hy (le_of_lt hx)

#print axioms signal_cap
#print axioms signal_continuous
#print axioms signal_bound
#print axioms signal_at

end ADM.Quantum.Motion.Moving
