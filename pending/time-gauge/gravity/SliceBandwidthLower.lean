import SliceBandwidthLowerEdge
import SliceHarmonic

/-! # Absolute bandwidth required by a time-discriminating Hardy packet -/
noncomputable section
namespace ADM.Slice.Bandwidth
open MeasureTheory Set Filter GroupLaw Hardy Confidence Confidence.Harmonic
open Gowdy.Weyl (fourier)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {B w e d T : ℝ} {x : Hardy.Space}

private theorem from_return {y : Vector} (hy : ‖y.val‖ = 1)
    (hd : 0 < d) (hT : 4*d < T) (he : e ≤ 1/2)
    (hr : ∀ t : ℝ, 2*d < |t| → |t| ≤ T/2 →
      ‖⟪y.val,Hardy.flow t y.val⟫_ℂ‖^2 + (max 0 (1-2*e))^2 ≤ 1) :
    Real.log (1/(4*e*(1-e))) / (2*(Real.pi*d*T/(T-4*d))) ≤ mean y := by
  have h := Estimate.domain (estimate (a := 2*d) (b := T/2) (by positivity) (by linarith))
    (x:=y) Hardy.group Hardy.floor hy
  rw [sub_zero] at h
  have hret : Real.exp (-(cost (2*d) (T/2)*mean y)) ≤
      Real.sqrt (1-(max 0 (1-2*e))^2) :=
    h _ (Real.sqrt_nonneg _) (fun t ha ht =>
      Real.le_sqrt_of_sq_le (le_sub_iff_add_le.mpr (hr t ha ht.le)))
  have hpos := Real.sqrt_pos.mp ((Real.exp_pos _).trans_le hret)
  have h' := pow_le_pow_left₀ (Real.exp_pos _).le hret 2
  rw [Real.sq_sqrt hpos.le,sq,← Real.exp_add,max_eq_right (by linarith : 0 ≤ 1-2*e)] at h'
  have hlog := Real.log_le_log (Real.exp_pos _) (h'.trans_eq
    (show 1-(1-2*e)^2 = 4*e*(1-e) by ring))
  rw [Real.log_exp] at hlog
  have hk : 0 < cost (2*d) (T/2) := cost_pos (by positivity) (by linarith)
  rw [← cost_clock hd hT,div_le_iff₀ (by positivity),one_div,Real.log_inv]
  linarith only [hlog]

/-- Each distance of the mean frequency from an edge is constrained.
The binary experiment may depend on the pair of times. -/
theorem edges {x : Vector} (hx : ‖x.val‖ = 1)
    (hp : Shift.Supported (Icc B (B+w)) (fourier (embed x.val)))
    (hd : 0 < d) (hT : 4*d < T) (he : e ≤ 1/2)
    (hr : Event.Pairs Hardy.flow x.val T d e) :
    Real.log (1/(4*e*(1-e))) / (2*(Real.pi*d*T/(T-4*d))) ≤ mean x - B ∧
    Real.log (1/(4*e*(1-e))) / (2*(Real.pi*d*T/(T-4*d))) ≤ B+w - mean x := by
  constructor
  · obtain ⟨y,hy,_,hm,hf⟩ := recentered (σ:=1) (p:=B) hx hp
      (measurePreserving_add_left volume B) (by intro r; ring)
      (by intro r h; exact ⟨by linarith only [h.1],by linarith only [h.2]⟩)
    rw [one_mul] at hm
    rw [← hm]
    apply from_return hy hd hT he
    intro t ha hb
    rw [hf,one_mul]
    exact hr.overlap Hardy.group hx ha hb
  · obtain ⟨y,hy,_,hm,hf⟩ := recentered (σ:=-1) (p:=B+w) hx hp
      (Measure.measurePreserving_sub_left volume (B+w)) (by intro r; ring)
      (by intro r h; exact ⟨by linarith only [h.2],by linarith only [h.1]⟩)
    rw [neg_one_mul,neg_sub] at hm
    rw [← hm]
    apply from_return hy hd hT he
    intro t ha hb
    rw [hf,neg_one_mul]
    exact hr.overlap Hardy.group hx (by rwa [abs_neg]) (by rwa [abs_neg])

/-- The two edge distances add to the band width. The carrier B drops out. -/
theorem width_both (hx : ‖x‖ = 1)
    (hp : Shift.Supported (Icc B (B+w)) (fourier (embed x)))
    (hd : 0 < d) (hT : 4*d < T) (he : e ≤ 1/2)
    (hr : Event.Pairs Hardy.flow x T d e) :
    Real.log (1/(4*e*(1-e))) / (Real.pi*d*T/(T-4*d)) ≤ w := by
  obtain ⟨hl,hu⟩ := edges (x:=⟨x,band_domain hp⟩) hx hp hd hT he hr
  have double (a k : ℝ) : a/k = 2*(a/(2*k)) := by rw [div_mul_eq_div_div_swap]; ring
  rw [double]
  linarith only [hl,hu]

theorem width (hx : ‖x‖ = 1)
    (hp : Shift.Supported (Icc B (B+w)) (fourier (embed x)))
    (hd : 0 < d) (hT : 4*d < T) (he : e ≤ 1/2)
    (hr : Event.Pairs Hardy.flow x T d e) :
    Real.log (1/(4*e*(1-e))) / (2*(Real.pi*d*T/(T-4*d))) ≤ w := by
  let y : Vector := ⟨x,band_domain hp⟩
  have hm : mean y < B+w := (strict_band y hx hp).2
  have hh := (edges (x:=y) hx hp hd hT he hr).1
  linarith only [hm,hh]

/-- Direct exponential lower bound, including the endpoint e=0 where the
totalized real logarithm alone would not exclude a perfect clock. -/
theorem error_floor (hx : ‖x‖ = 1)
    (hp : Shift.Supported (Icc B (B+w)) (fourier (embed x)))
    (hd : 0 < d) (hT : 4*d < T) (he : e ≤ 1/2)
    (hr : Event.Pairs Hardy.flow x T d e) :
    Real.exp (-(Real.pi*d*T/(T-4*d)*w)) ≤ 4*e*(1-e) := by
  obtain ⟨m,hm,h⟩ := fixed_state Hardy.group Hardy.floor hx hd.le hT
  have he' : 0 < e := hm.trans_le (h e hr)
  have h₀ : 0 < 4*e*(1-e) := mul_pos (by positivity) (by linarith)
  have hk : 0 < Real.pi*d*T/(T-4*d) := by
    rw [← cost_clock hd hT]
    exact cost_pos (by positivity) (by linarith)
  have hb := width_both hx hp hd hT he hr
  rw [div_le_iff₀ hk,one_div,Real.log_inv] at hb
  exact (Real.le_log_iff_exp_le h₀).mp (by linarith only [hb])

#print axioms error_floor
#print axioms edges
#print axioms width_both
#print axioms width
end ADM.Slice.Bandwidth
