import ScaleTTPairJet

/-! # The unique instantaneous width for every tensor site -/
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


variable {S : Finset Site} {s c r t : ℝ} (b : Frame)

theorem pair_freq_pos (i : Site) : 0 < freq i.1.val :=
  LatticeTT.freq_pos (TensorForm.forward_ne i.1.property)

theorem Frame.pair_zero_iff (r : ℝ) (i : Site) :
    b.pairAmplitude r i = 0 ↔ b.width i ^ 2 = Real.exp r ^ 2 * freq i.1.val / 2 := by
  have hx := b.pos i
  have ha := Real.exp_pos r
  have hk := pair_freq_pos i
  rw [Frame.pairAmplitude,mul_eq_zero,or_iff_right b.hbar_pos.ne',sub_eq_zero,
    ← LatticeTT.freq_sq,div_eq_div_iff (by positivity) (by positivity)]
  have hs := sq_eq_sq₀ (show 0 ≤ Real.exp r ^ 2 * freq i.1.val by positivity)
    (show 0 ≤ 2 * b.width i ^ 2 by positivity)
  constructor
  · intro he
    have eq := hs.mp (by linarith only [he])
    linarith
  · intro he
    have eq := hs.mpr (by linarith)
    linarith only [eq]

theorem Frame.oneEnergy_match (i : Site)
    (hw : b.width i ^ 2 = Real.exp r ^ 2 * freq i.1.val / 2) :
    b.oneEnergy r i = b.hbar * freq i.1.val / Real.exp r := by
  have he := (b.pair_zero_iff r i).mpr hw
  rw [Frame.pairAmplitude,mul_eq_zero,or_iff_right b.hbar_pos.ne',sub_eq_zero] at he
  rw [Frame.oneEnergy,he,hw]
  have := Real.exp_pos r
  field_simp
  ring

theorem Frame.gap (r : ℝ) (i : Site) :
    b.oneEnergy r i ^ 2 - b.pairAmplitude r i ^ 2 =
      (b.hbar * freq i.1.val / Real.exp r) ^ 2 := by
  have hx := b.pos i
  have ha := Real.exp_pos r
  rw [Frame.oneEnergy,Frame.pairAmplitude,← LatticeTT.freq_sq,sq_sub_sq]
  generalize Real.exp r = a at *
  generalize b.width i = w at *
  field_simp
  ring

theorem Frame.oneEnergy_pos (r : ℝ) (i : Site) : 0 < b.oneEnergy r i := by
  have hk := pair_freq_pos i
  have hw := b.pos i
  have hb := b.hbar_pos
  rw [Frame.oneEnergy,← LatticeTT.freq_sq]
  positivity

theorem Frame.oneEnergy_min (r : ℝ) (i : Site) :
    b.hbar * freq i.1.val / Real.exp r ≤ b.oneEnergy r i := by
  apply le_of_sq_le_sq _ (b.oneEnergy_pos r i).le
  rw [← b.gap]
  exact sub_le_self _ (sq_nonneg _)

theorem Frame.oneEnergy_min_iff (r : ℝ) (i : Site) :
    b.oneEnergy r i = b.hbar * freq i.1.val / Real.exp r ↔
      b.width i ^ 2 = Real.exp r ^ 2 * freq i.1.val / 2 := by
  refine ⟨fun he => ?_,fun hw => b.oneEnergy_match i hw⟩
  apply (b.pair_zero_iff r i).mp
  have hh := b.gap r i
  rw [he,sub_eq_self] at hh
  exact sq_eq_zero_iff.mp hh

def Frame.epoch (i : Site) : ℝ := Real.log (Real.sqrt (2 * b.width i ^ 2 / freq i.1.val))

theorem Frame.epoch_width (i : Site) :
    b.width i ^ 2 = Real.exp (b.epoch i) ^ 2 * freq i.1.val / 2 := by
  have hx := b.pos i
  have hk := pair_freq_pos i
  rw [Frame.epoch,Real.exp_log (by positivity),Real.sq_sqrt (by positivity)]
  field_simp

theorem Frame.pair_zero_iff_epoch (r : ℝ) (i : Site) :
    b.pairAmplitude r i = 0 ↔ r = b.epoch i := by
  rw [b.pair_zero_iff]
  constructor
  · intro hw
    have hk := pair_freq_pos i
    have he : Real.exp r ^ 2 = Real.exp (b.epoch i) ^ 2 := by
      apply mul_right_cancel₀ hk.ne'
      linarith only [hw,b.epoch_width i]
    exact Real.exp_injective ((sq_eq_sq₀ (Real.exp_pos r).le (Real.exp_pos _).le).mp he)
  · rintro rfl
    exact b.epoch_width i

#print axioms Frame.pair_zero_iff
#print axioms Frame.gap
#print axioms Frame.oneEnergy_min
#print axioms Frame.oneEnergy_min_iff
#print axioms Frame.pair_zero_iff_epoch
end ADM.Quantum.ScaleTT
