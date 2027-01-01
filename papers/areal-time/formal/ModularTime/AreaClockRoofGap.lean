import ModularTime.AreaClockRoofMix

/-! Strict price of a common decomposition in a two-frequency test.
Both frequencies must have a positive reference gap. -/
noncomputable section
namespace ModularTime.Gowdy.ClockRoof
open Real Finset Set
set_option maxHeartbeats 1450000
variable {ι : Type*} {S : Finset ι} {t q : ι → ℝ}
  {k l K L d D a x p : ℝ}

theorem incompatible (hp : p ∈ Icc (0:ℝ) 1) (hx : 0 < x) (hm : x^2 < a*(1-a))
    (hk : k*L ≠ K*l) (h : line k l a*off p = line k l p*x)
    (h' : line K L a*off p = line K L p*x) : False := by
  unfold line at h h'
  have hd : k*L-K*l ≠ 0 := sub_ne_zero.mpr hk
  have hv : off p = x := by
    apply mul_left_cancel₀ hd
    linear_combination (L-K)*h+(k-l)*h'
  have hq : a*off p = p*x := by
    apply mul_left_cancel₀ hd
    linear_combination L*h-l*h'
  rw [hv] at hq
  have he := mul_right_cancel₀ hx.ne' hq
  rw [he,← hv,off_eq hp] at hm
  exact lt_irrefl _ hm

theorem Mix.strict (m : Mix S t q a x) (hx : 0 < x) (hm : x^2 < a*(1-a))
    (hk : 0 < k) (hl : 0 < l) (hK : 0 < K) (hL : 0 < L)
    (hd : 0 < d) (hD : 0 < D) (h : k*L ≠ K*l) :
    price k l d a x + price K L D a x < total S t q k l d + total S t q K L D := by
  have h1 := m.estimate hk hl hd
  have h2 := m.estimate hK hL hD
  by_contra! hf
  have he : price k l d a x = total S t q k l d := by linarith only [h1.1,h2.1,hf]
  have he' : price K L D a x = total S t q K L D := by linarith only [h1.1,h2.1,hf]
  have hz : ∑ i ∈ S, t i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rcases (m.wt i hi).eq_or_lt with h0|ht
    · exact h0.symm
    exact (incompatible (m.points i hi) hx hm h (h1.2 he i hi ht) (h2.2 he' i hi ht)).elim
  linarith only [hz,m.mass]

theorem weight_mismatch {s t y z : ℝ}
    (hst : t < s) (hy : 0 ≤ y) (hz : y < z) (ht : 0 < t) :
    (√(y^2+s)/2)*(√(z^2+t)/2) ≠ (√(z^2+s)/2)*(√(y^2+t)/2) := by
  have hs := ht.trans hst
  intro he
  have hf := congrArg (fun x : ℝ => x^2) he
  dsimp only at hf
  rw [mul_pow,mul_pow,div_pow,div_pow,div_pow,div_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at hf
  have hh := mul_pos (sub_pos.mpr hst) (sub_pos.mpr (pow_lt_pow_left₀ hz hy (by decide : 2 ≠ 0)))
  linarith only [hf,hh]

end ModularTime.Gowdy.ClockRoof
