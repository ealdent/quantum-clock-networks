import ScaleTTPairFrames

/-! # The signed pair response in fixed and scale-dependent frames -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeChart Bargmann
open LatticeTT (freqSq freq)
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 970000


variable {S : Finset Site} {s c r t : ℝ} (b : Frame) (u : LatticeChart.Chart S s c)

theorem Frame.pair_strictMono (i : Site) : StrictMono (fun r => b.pairAmplitude r i) := by
  intro r t hrt
  have hs := Real.exp_lt_exp.mpr hrt
  have hw := b.pos i
  have hk := pair_freq_pos i
  simp only [Frame.pairAmplitude,← LatticeTT.freq_sq]
  apply mul_lt_mul_of_pos_left _ b.hbar_pos
  apply sub_lt_sub
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hs (by positivity)) (by positivity)
  · exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (pow_lt_pow_left₀ hs (Real.exp_pos r).le (by decide))

theorem matrix_pair_lt_iff (h : Inside s u.t ((r,0,0) : Input S))
    (ht : Inside s u.t ((t,0,0) : Input S)) (i : ↥S) :
    (matrix b u r {(i,true),(i,false)} 0).re <
    (matrix b u t {(i,true),(i,false)} 0).re ↔ r < t := by
  rw [matrix_pair_eq b u h,matrix_pair_eq b u ht,Complex.ofReal_re,Complex.ofReal_re]
  exact (b.pair_strictMono i.val).lt_iff_lt

theorem matrix_pair_inj (h : Inside s u.t ((r,0,0) : Input S))
    (ht : Inside s u.t ((t,0,0) : Input S)) (i : ↥S) :
    matrix b u r {(i,true),(i,false)} 0 = matrix b u t {(i,true),(i,false)} 0 ↔ r = t := by
  rw [matrix_pair_eq b u h,matrix_pair_eq b u ht,Complex.ofReal_inj]
  exact (b.pair_strictMono i.val).injective.eq_iff

/-- The pair amplitude and the diagonal energy together remove the frame width.
The reconstruction requires a known normalized unit and wave number. -/
theorem matrix_scale (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S) (d : Bool) :
    Real.log (b.hbar * freq i.val.1.val /
      Real.sqrt ((matrix b u r {(i,d)} {(i,d)}).re ^ 2 -
        (matrix b u r {(i,true),(i,false)} 0).re ^ 2)) = r := by
  rw [matrix_one_one b u h,sameAmplitude,if_pos rfl,Complex.ofReal_re,
    matrix_pair_eq b u h,Complex.ofReal_re]
  change Real.log (_ / Real.sqrt (b.oneEnergy r i.val ^ 2 - _)) = _
  have hh := b.hbar_pos
  have hk := pair_freq_pos i.val
  rw [b.gap,Real.sqrt_sq (by positivity),div_div_eq_mul_div]
  have hv : b.hbar * freq i.val.1.val * Real.exp r / (b.hbar * freq i.val.1.val) =
      Real.exp r := by field_simp
  rw [hv,Real.log_exp]

/-- A second frame with the same normalization and twice every width.
This choice is independent of the unknown scale. -/
def Frame.doubled : Frame where
  width i := 2 * b.width i
  pos i := mul_pos zero_lt_two (b.pos i)
  unit := b.unit
  positive := b.positive

theorem Frame.one_from_pair (r : ℝ) (i : Site) :
    (17 * b.pairAmplitude r i - 8 * b.doubled.pairAmplitude r i) / 15 = b.oneEnergy r i := by
  have hw := b.pos i
  have ha := Real.exp_pos r
  simp only [Frame.pairAmplitude,Frame.oneEnergy,Frame.doubled,Frame.hbar]
  field_simp
  ring

/-- Recover the diagonal coefficient from two zero-total-momentum pair entries. -/
theorem matrix_one_from_pair (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S) (d : Bool) :
    (17 * (matrix b u r {(i,true),(i,false)} 0).re -
      8 * (matrix b.doubled u r {(i,true),(i,false)} 0).re) / 15 =
        (matrix b u r {(i,d)} {(i,d)}).re := by
  rw [matrix_pair_eq b u h,matrix_pair_eq b.doubled u h,matrix_one_one b u h,
    sameAmplitude,if_pos rfl,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_re]
  exact b.one_from_pair r i.val

/-- Reconstruction from two signed, phase-calibrated pair matrix entries alone.
No one-particle state is used in the inputs. -/
theorem matrix_scale_neutral (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S) :
    let p := (matrix b u r {(i,true),(i,false)} 0).re
    let q := (matrix b.doubled u r {(i,true),(i,false)} 0).re
    Real.log (b.hbar * freq i.val.1.val / Real.sqrt (((17 * p - 8 * q) / 15) ^ 2 - p ^ 2)) = r := by
  dsimp only
  rw [matrix_one_from_pair b u h i true]
  exact matrix_scale b u h i true

/-- A three-frame intensity contrast. All inputs are squared moduli. -/
def contrast (p q v : ℝ) : ℝ := (32 * (p + v) - 514 * q) / 225

theorem Frame.pair_intensity (r : ℝ) (i : Site) :
    contrast (b.pairAmplitude r i ^ 2) (b.doubled.pairAmplitude r i ^ 2)
      (b.doubled.doubled.pairAmplitude r i ^ 2) = (b.hbar * freq i.1.val / Real.exp r) ^ 2 := by
  have h₀ : b.pairAmplitude r i =
      (17 * b.doubled.pairAmplitude r i + 15 * b.doubled.oneEnergy r i) / 8 := by
    have hw := b.pos i
    have ha := Real.exp_pos r
    simp only [Frame.pairAmplitude,Frame.oneEnergy,Frame.doubled,Frame.hbar]
    field_simp
    ring
  have h₂ : b.doubled.doubled.pairAmplitude r i =
      (17 * b.doubled.pairAmplitude r i - 15 * b.doubled.oneEnergy r i) / 8 := by
    linarith only [b.doubled.one_from_pair r i]
  rw [h₀,h₂,contrast,show b.hbar = b.doubled.hbar from rfl,← b.doubled.gap]
  ring

/-- Only vacuum-to-opposite-pair intensities, at three preset widths. -/
def intensity (r : ℝ) (i : ↥S) : ℝ :=
  Complex.normSq (matrix b u r {(i,true),(i,false)} 0)

theorem intensity_eq (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S) :
    intensity b u r i = b.pairAmplitude r i.val ^ 2 := by
  rw [intensity,matrix_pair_eq b u h,Complex.normSq_ofReal,sq]

theorem matrix_intensity_contrast (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S) :
    contrast (intensity b u r i) (intensity b.doubled u r i) (intensity b.doubled.doubled u r i) =
      (b.hbar * freq i.val.1.val / Real.exp r) ^ 2 := by
  rw [intensity_eq b u h,intensity_eq b.doubled u h,intensity_eq b.doubled.doubled u h]
  exact b.pair_intensity r i.val

theorem matrix_scale_intensity (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S) :
    Real.log (b.hbar * freq i.val.1.val / Real.sqrt
      (contrast (intensity b u r i) (intensity b.doubled u r i) (intensity b.doubled.doubled u r i))) =
      r := by
  have hh := b.hbar_pos
  have hk := pair_freq_pos i.val
  rw [matrix_intensity_contrast b u h,Real.sqrt_sq (by positivity),div_div_eq_mul_div]
  have hv : b.hbar * freq i.val.1.val * Real.exp r / (b.hbar * freq i.val.1.val) =
      Real.exp r := by field_simp
  rw [hv,Real.log_exp]

theorem matrix_intensity_error (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S)
    {p q v ε : ℝ} (hp : |p - intensity b u r i| ≤ ε)
    (hq : |q - intensity b.doubled u r i| ≤ ε)
    (hv : |v - intensity b.doubled.doubled u r i| ≤ ε) :
    |contrast p q v - (b.hbar * freq i.val.1.val / Real.exp r) ^ 2| ≤ 578 * ε / 225 := by
  rw [← matrix_intensity_contrast b u h i,contrast,contrast]
  rw [abs_le] at hp hq hv ⊢
  constructor <;> linarith

/-- The fixed-frame logarithmic scale derivative also identifies the one-particle energy. -/
theorem Frame.pair_deriv (r : ℝ) (i : Site) :
    HasDerivAt (fun t => b.pairAmplitude t i)
      (2 * b.oneEnergy r i - b.pairAmplitude r i) r := by
  have hA := ((Real.hasDerivAt_exp r).mul_const (freqSq i.1.val)).div_const (4 * b.width i ^ 2)
  have hB := (hasDerivAt_const r (b.width i ^ 2)).div ((Real.hasDerivAt_exp r).pow 3)
    (show Real.exp r ^ 3 ≠ 0 by positivity)
  have hp := (hA.sub hB).const_mul b.hbar
  convert hp using 1
  rw [Frame.oneEnergy,Frame.pairAmplitude,Pi.pow_apply]
  have hw := b.pos i
  have ha := Real.exp_pos r
  field_simp
  ring

private theorem nearby (h : Inside s u.t ((r,0,0) : Input S)) :
    ∀ᶠ t in 𝓝 r, Inside s u.t ((t,0,0) : Input S) :=
  (show Continuous (fun t : ℝ => ((t,0,0) : Input S)) by fun_prop).continuousAt.eventually h.nhds

theorem matrix_pair_deriv (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S) :
    HasDerivAt (fun t => matrix b u t {(i,true),(i,false)} 0)
      (Complex.ofReal (2 * b.oneEnergy r i.val - b.pairAmplitude r i.val)) r := by
  apply (b.pair_deriv r i.val).ofReal_comp.congr_of_eventuallyEq
  filter_upwards [nearby u h] with t ht
  exact matrix_pair_eq b u ht i

theorem matrix_pair_deriv_at_zero (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S)
    (hz : matrix b u r {(i,true),(i,false)} 0 = 0) :
    HasDerivAt (fun t => matrix b u t {(i,true),(i,false)} 0)
      (Complex.ofReal (2 * b.hbar * freq i.val.1.val / Real.exp r)) r := by
  have hw := (matrix_pair_zero_iff b u h i).mp hz
  have hd := matrix_pair_deriv b u h i
  rw [b.oneEnergy_match i.val hw,(b.pair_zero_iff r i.val).mpr hw,sub_zero,
    ← mul_div_assoc,← mul_assoc] at hd
  exact hd

theorem matrix_pair_fixed (unit : ℝ) (hu : 0 < unit)
    (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S) :
    HasDerivAt (fun t => matrix (Frame.instant r unit hu) u t {(i,true),(i,false)} 0)
      (Complex.ofReal (2 * unit^2 * freq i.val.1.val / Real.exp r)) r :=
  matrix_pair_deriv_at_zero _ u h i
    (matrix_low_instant unit hu u h _ (Multiset.card_pair _ _).le)

theorem matrix_pair_tracking (unit : ℝ) (hu : 0 < unit)
    (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S) :
    HasDerivAt (fun t => matrix (Frame.instant t unit hu) u t {(i,true),(i,false)} 0)
      0 r := by
  apply (hasDerivAt_const r (0 : ℂ)).congr_of_eventuallyEq
  filter_upwards [nearby u h] with t ht
  exact matrix_low_instant unit hu u ht _ (Multiset.card_pair _ _).le

#print axioms matrix_pair_lt_iff
#print axioms matrix_pair_inj
#print axioms matrix_scale
#print axioms matrix_one_from_pair
#print axioms matrix_scale_neutral
#print axioms matrix_intensity_contrast
#print axioms matrix_scale_intensity
#print axioms matrix_intensity_error
#print axioms matrix_pair_deriv
#print axioms matrix_pair_deriv_at_zero
#print axioms matrix_pair_fixed
#print axioms matrix_pair_tracking
end ADM.Quantum.ScaleTT
