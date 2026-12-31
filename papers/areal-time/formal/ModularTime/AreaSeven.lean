import ModularTime.AreaLimit

/-! Exact propagation and disjointness thresholds for initial data retaining
the WKB amplitude derivative, on every trajectory satisfying the moment laws. -/
noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter Moments
open scoped Topology
set_option maxHeartbeats 850000
variable {h s t z p : ℝ}

namespace Moments
variable (m : Moments h)

include m in
theorem endpoints (hz : 0 < z) (hh : h ≤ z) :
    rate h z ≤ 2 ∧ 0 ≤ adShear h z ∧ adShear h z ≤ 1 := by
  have hp := m.hp
  have hr := rate_one h z
  have hr0 := rate_pos h z
  have h1 : 0 ≤ h/z := by positivity
  have h2 : h/z ≤ 1 := (div_le_one hz).mpr hh
  rw [adShear_eq]
  refine ⟨by nlinarith [rate_sq h z,show q h z ≤ 2 by unfold q; nlinarith], by positivity,?_⟩
  rw [div_le_one (by positivity)]
  nlinarith only [pow_le_pow_left₀ hp.le hh 3,pow_pos hz 3,
    mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) hr) (pow_pos hz 3).le]

/-- Two local excesses bound each other up to a squared shear. -/
theorem compare_forms (hz : 0 < z) (hh : h ≤ z) :
    m.excess z ≤ 4*m.adExcess z + 4*(adShear h z)^2 ∧
    m.adExcess z ≤ 4*m.excess z + 4*(adShear h z)^2 ∧
    (adShear h z)^2*m.P z ≤ 2*rate h z*(m.excess z+m.adExcess z) := by
  have hp := m.pos z hz
  have hr := rate_pos h z
  have hr1 := rate_one h z
  have he := m.nonnegative hz
  have ha := m.adExcess_nonneg hz
  obtain ⟨_,hb,hb1⟩ := m.endpoints hz hh
  let b := adShear h z
  let r := rate h z
  let q := m.Q z-2*b*m.R z+b^2*m.P z
  have hq : 1+(m.R z-b*m.P z)^2 ≤ m.P z*q := by
    unfold q
    nlinarith only [m.heis z hz]
  have aux (Q R e : ℝ) (hqr : 1+R^2 ≤ m.P z*Q)
      (heq : e = r*m.P z+Q/r-2) :
      R^2 ≤ r*m.P z*e ∧ m.P z ≤ r*(e+2) := by
    have hr0 : 0 < r := hr
    have hQ : 0 < Q := pos_of_mul_pos_right (by linarith [sq_nonneg R]) hp.le
    constructor
    · have hi : r*m.P z*e = (r*m.P z-1)^2 + m.P z*Q-1 := by
        rw [heq]; field_simp; ring
      linarith [sq_nonneg (r*m.P z-1)]
    · rw [heq,sub_add_cancel,mul_add,mul_div_cancel₀ _ hr0.ne']
      have ht : 1 ≤ r := hr1
      nlinarith only [hQ,mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (n:=2) ht)) hp.le]
  obtain ⟨h1,h2⟩ := aux _ _ (m.excess z) (m.heis z hz) rfl
  obtain ⟨h3,h4⟩ := aux _ _ (m.adExcess z) hq (m.adExcess_form z)
  have hsq : b^2 ≤ 1 := by unfold b; nlinarith
  have hi : r*(m.adExcess z-m.excess z) = -2*b*m.R z+b^2*m.P z := by
    rw [m.adExcess_form z]
    unfold excess load b r
    field_simp
    ring
  have key (a f X : ℝ) (hm : 0 ≤ f) (hu : m.P z ≤ r*(f+2))
      (hv : X^2 ≤ r*m.P z*f) (hw : r*(a-f) = 2*b*X+b^2*m.P z) :
      a ≤ 4*f+4*b^2 := by
    have hr0 : 0 < r := hr
    have bound : 2*b*X ≤ r*f+b^2*m.P z := by
      apply le_of_mul_le_mul_left _ hp
      nlinarith only [hv,sq_nonneg (b*m.P z-X)]
    apply le_of_mul_le_mul_left _ hr0
    linarith only [bound,hw,mul_le_mul_of_nonneg_left hu (sq_nonneg b),
      mul_le_mul_of_nonneg_left hsq (mul_nonneg hr0.le hm)]
  refine ⟨key _ _ (m.R z-b*m.P z) ha h4 h3 (by linarith only [hi]),
    key _ _ (-m.R z) he h2 (by rwa [neg_sq]) (by linarith only [hi]),?_⟩
  apply le_of_mul_le_mul_left _ hp
  change m.P z * (b^2 * m.P z) ≤ m.P z * (2*r*(m.excess z+m.adExcess z))
  nlinarith only [h1,h3,sq_nonneg (2*m.R z-b*m.P z)]

theorem transport_ad (hs : 0 < s) (ht : 0 < t)
    (hh : h ≤ min s t) (hu : h ≤ 1)
    (hsmall : change s t*h ≤ 1/2) (hcost : cost s t*h^3 ≤ 1) :
    m.adExcess t ≤ 1635*m.adExcess s +
      (4*scaled h s + 2 + scaled h t)*h^8 := by
  have he := m.adExcess_nonneg hs
  have hj := m.track_pos s
  have h1 := hh.trans (min_le_left _ _)
  have h2 := hh.trans (min_le_right _ _)
  have hb : m.track t ≤ 2*m.track s := by
    linarith only [(abs_le.mp (m.move hs ht hu hsmall)).2,mul_le_mul_of_nonneg_right hsmall hj.le]
  have hu1 := m.track_upper s
  have hu2 := m.dist_upper t
  rw [mismatch_eq] at hu1 hu2
  by_cases e : m.adExcess s ≤ 1
  · obtain ⟨a,b⟩ := m.ad_near hs h1 e
    linarith only [a,b,hu1,hu2,hb,m.ad_reverse t,m.impurity_conserved hs ht]
  · have a := (m.compare_forms hs h1).1
    have b := (m.compare_forms ht h2).2.1
    obtain ⟨_,c,d⟩ := m.endpoints hs h1
    obtain ⟨_,f,g⟩ := m.endpoints ht h2
    have hpow : (cost s t)^2*h^6 ≤ 1 := by
      have i := pow_le_pow_left₀ (mul_nonneg (cost_pos hs ht).le
        (pow_pos m.hp 3).le) hcost 2
      rw [mul_pow,← pow_mul,one_pow] at i
      exact i
    have nonneg (z : ℝ) : 0 ≤ scaled h z := by unfold scaled Track.normSq; positivity
    have hx : 0 ≤ (4*scaled h s+2+scaled h t)*h^8 := by
      have := nonneg s
      have := nonneg t
      positivity
    nlinarith only [a,b,c,d,f,g,m.transport hs ht hcost,hpow,hx,e]

end Moments

namespace Waves
variable (w : Waves)

theorem move_ad (hs : 0 < s) (ht : 0 < t) (hp : p < 7)
    (hreg : budget p (fun n => (w n).adExcess s)) :
    budget p (fun n => (w n).adExcess t) := by
  have h8 : budget p (fun n => (tick n)^8) :=
    budget.power (a:=8) (C:=1) (by norm_num; linarith)
      (fun n => by rw [one_mul, abs_of_pos (pow_pos (tick_pos n) 8)])
  have hc := small_tick.const_mul (change s t)
  have hk := (small_tick.pow 3).const_mul (cost s t)
  norm_num at hc hk
  have hlim := (((scaled_limit s).const_mul 4).add_const 2).add (scaled_limit t)
  let C := 4*(9/(128*s^8))+2+9/(128*t^8)+1
  have hu : ∀ᶠ n in atTop, 4*scaled (tick n) s+2+scaled (tick n) t < C :=
    hlim.eventually (gt_mem_nhds (by unfold C; linarith))
  unfold budget at *
  refine Summable.of_norm_bounded_eventually_nat
    ((hreg.mul_left 1635).add (h8.mul_left C)) ?_
  filter_upwards [hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hk.eventually (gt_mem_nhds zero_lt_one),small_tick.eventually (gt_mem_nhds (lt_min hs ht)),hu]
    with n h1 h2 h3 h4
  have hi := (w n).transport_ad hs ht h3.le (tick_unit n) h1.le h2.le
  have hle := hi.trans (add_le_add_left (mul_le_mul_of_nonneg_right h4.le (by positivity)) _)
  have hnn := (w n).adExcess_nonneg ht
  have hpos := (Real.rpow_pos_of_pos (tick_pos n) (-p)).le
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hpos hnn)]
  exact (mul_le_mul_of_nonneg_left hle hpos).trans_eq (by ring)

theorem conserved_subseven (hs : 0 < s) (ht : 0 < t) (hp : p < 7) :
    budget p (fun n => (w n).adExcess s) ↔ budget p (fun n => (w n).adExcess t) :=
  ⟨w.move_ad hs ht hp,w.move_ad ht hs hp⟩

theorem disjoint_seven (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) (hp : 7 ≤ p) :
    ¬(budget p (fun n => (w n).adExcess s) ∧ budget p (fun n => (w n).adExcess t)) := by
  rintro ⟨h1,h2⟩
  have ha := h1.lower hp
  have hb := h2.lower hp
  have hc : budget 7 (fun n => (w n).adExcess s+(w n).adExcess t) := by
    unfold budget at *
    simpa only [mul_add] using ha.add hb
  have a (n : ℕ) := (w n).adExcess_nonneg hs
  have b (n : ℕ) := (w n).adExcess_nonneg ht
  obtain ⟨j,hj,hlim⟩ := quiet_subseq (fun i => add_nonneg (a i) (b i)) hc
  apply hne
  apply quiet_unique (w:=w) hs ht hj
  · exact squeeze_zero (fun _ => div_nonneg (a _) (by positivity))
      (fun _ => div_le_div_of_nonneg_right (le_add_of_nonneg_right (b _)) (by positivity)) hlim
  · exact squeeze_zero (fun _ => div_nonneg (b _) (by positivity))
      (fun _ => div_le_div_of_nonneg_right (le_add_of_nonneg_left (a _)) (by positivity)) hlim

end Waves
end ModularTime.Gowdy
