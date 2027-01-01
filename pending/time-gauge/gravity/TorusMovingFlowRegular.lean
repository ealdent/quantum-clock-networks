import TorusMovingFlowJet

/-! # Regularity of the moving comparison

The reference may leave the observation window beyond its endpoints. Bound its
wave slopes by the actual Hamiltonian rate there, uniformly on the compact
range of the smoothly cut time parameter.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Ball Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E K : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : Input} {γ : ℝ → Input}

open TorusAtlas (frame frame_read)
open TorusAtlas.Project (readout readout_eq)
open LatticeAtlas (envelope_pos)

private theorem coeff_le (b : Coord) (i : TensorForm.Index) :
    |readout (frame b) i| ≤ ‖b‖ := by
  rw [readout_eq,TensorForm.amplitude,frame_read,LatticeAtlas.coefficient,abs_mul,abs_of_pos (envelope_pos i)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (envelope_small _)).trans ?_
  rw [← Real.norm_eq_abs]
  exact (b.2.norm_coe_le_norm i).trans (norm_snd_le _)

theorem wave_control (h : TorusAtlas.Homogeneous.Rate u d v) (i : Site) :
    TestsWave (clockJet u d) i ‖v‖ := by
  intro k
  have hq : readout (frame v.2.1) (idx i k) = clockJet u d (0,0,wave i k) :=
    h.position.2 _
  have hp : readout (frame v.2.2) (idx i k) = -clockJet u d (0,wave i k,0) := by
    have hm := h.momentum.2 (idx i k)
    rw [TorusAtlas.Atlas.force,neg_mul] at hm
    exact hm
  constructor
  · rw [← abs_neg (clockJet u d _),← hp]
    exact (coeff_le _ _).trans ((norm_snd_le _).trans (norm_snd_le _))
  · rw [← hq]
    exact (coeff_le _ _).trans ((norm_fst_le _).trans (norm_snd_le _))

private theorem grad_abs (u : Atlas s c) (d v : Input) :
    |fderiv ℝ u.H d v| = |c/4| * |clockJet u d v| := by
  have he : fderiv ℝ u.H d v = -(c/4) * clockJet u d v := by
    rw [clockJet,ContinuousLinearMap.smul_apply,smul_eq_mul]
    field_simp [u.branch]
  rw [he,abs_mul,abs_neg]

namespace Segment
variable (q : Segment u a T ε γ)
include q

theorem regular (w : Window u a) : RegularError s a (detector u T ε γ) := by
  obtain ⟨B,hB,hc⟩ := clock_rapid w 0
  obtain ⟨A,hA,ha⟩ := q.rate_bound a
  refine regular_from_box (fun _ hy => q.detector_smooth w hy)
    ⟨exp (a-s) * (|c/4| * B + |c/4| * A),by positivity,fun d hd i k => ?_⟩
  have ht := (domain_iff.mp hd).1
  obtain ⟨v,hv,hr⟩ := ha _ ht
  have h₁ := wave_control hr i k
  have hu : summand i ≤ 1 := div_le_self zero_le_one (LatticeAtlas.loss_one (idx i 0))
  have he : exp (-d.1) ≤ exp (a-s) := Real.exp_le_exp.mpr (by linarith only [(abs_le.mp ht).1])
  have hh (y : Input) (hy : low y = 0)
      (h : |clockJet u d y| ≤ summand i * B / siteFreq i ^ 0)
      (h' : |clockJet u (extendPath T ε γ (d.1-s)) y| ≤ ‖v‖) :
      |energyJet (detector u T ε γ) (weaken d) y| ≤ exp (a-s) * (|c/4| * B + |c/4| * A) := by
    rw [q.wave_jet w hd hy,abs_mul,abs_of_pos (Real.exp_pos _)]
    rw [pow_zero,div_one] at h
    refine mul_le_mul he ((abs_sub _ _).trans ?_) (abs_nonneg _) (Real.exp_pos _).le
    rw [grad_abs,grad_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left (h.trans (mul_le_of_le_one_left hB hu))
        (abs_nonneg _)) (mul_le_mul_of_nonneg_left (h'.trans hv) (abs_nonneg _))
  exact ⟨hh _ rfl (hc d hd i k).1 h₁.1,hh _ rfl (hc d hd i k).2 h₁.2⟩

#print axioms wave_control
#print axioms regular

end Segment
end ADM.Quantum.Motion.Moving
