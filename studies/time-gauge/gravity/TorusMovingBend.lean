import TorusMovingBendRest

/-! # Weighted quadratic remainder for the genuine moving reduced chart -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball frame)
open TorusAtlas.Local (JointAt)
open TorusAtlas.Complementary (mid)
open TorusLapse (Cap)
open Real (exp)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000

variable {s c ε : ℝ} {u : Atlas s c} {d z : Input}

open Taylor (gap kinetic data origin)
open Rest (step)

theorem mass_near (b : Gauge u) :
    ∀ᶠ z in 𝓝 (center s), ∀ x, eval x (mass b z) ∈ Icc (1/2:ℝ) 2 := by
  have h := field_small ((joint_mass b).sub JointAt.one)
    (by rw [mass_center,sub_self]) (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [h] with z hz x
  have hx := hz x
  rw [map_sub,map_one] at hx
  exact ⟨by linarith only [(abs_le.mp hx).1],by linarith only [(abs_le.mp hx).2]⟩

namespace Rest

theorem mass_abs (b : Gauge u) :
    ∀ᶠ z in 𝓝 (center s), ∀ x, |eval x (mass b z)| ≤ 2 := by
  filter_upwards [mass_near b] with z hz x
  exact abs_le.mpr ⟨by linarith only [(hz x).1],(hz x).2⟩

theorem gap_bound (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (diagonal s), ∀ x : Point,
      |gap kinetic (data u p.2 x) (step (displacement p.1 p.2) x)| ≤
      K * ‖data u p.2 x - vacuum u p.2 x‖ * ‖step (displacement p.1 p.2) x‖^2 := by
  obtain ⟨K,r,hK,hr,hg⟩ := Taylor.gap_lip Taylor.kinetic_center
  refine ⟨K,hK,?_⟩
  have hz := continuous_snd.tendsto (diagonal s)
  filter_upwards [u.near.prod_nhds u.near,hz.eventually (Taylor.data_small u hr),
    step_small u hr] with p hp ht hs x
  have hh := hg _ _ _ (ht x) ((vacuum_close u p.2 x).trans_lt (ht x)) (hs x)
  rwa [vacuum_zero hp.1 hp.2,sub_zero] at hh

theorem gap_unit (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (diagonal s), ∀ x : Point,
      |gap kinetic (data u p.2 x) (step (displacement p.1 p.2) x)| ≤
      K * ‖step (displacement p.1 p.2) x‖^2 := by
  obtain ⟨K,hK,h⟩ := gap_bound u
  refine ⟨K,hK,?_⟩
  filter_upwards [h,(continuous_snd.tendsto (diagonal s)).eventually
    (Taylor.data_small u one_pos)] with p hp ht x
  exact (hp x).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hK.le ((momentum_close u p.2 x).trans (ht x).le)) (sq_nonneg _))

end Rest

/-- The expansion coefficient is uniformly small with the actual reference
momentum, also on data with nonzero mode content. -/
theorem rest_momentum (b : Gauge u) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (diagonal s), ∀ r : ℝ, 0 ≤ r →
      (∀ x, Cap x (u.P p.2) r) →
      |movingRest b p.1 p.2| ≤ K * r * M (displacement p.1 p.2)^2 := by
  obtain ⟨K,hK,h⟩ := Rest.gap_bound u
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [h,u.near.prod_nhds u.near,
    (continuous_snd.tendsto (diagonal s)).eventually (Rest.mass_abs b)] with p hp hb hw r hr hv
  apply Rest.avg_step (by positivity)
  intro x
  have hx : ‖data u p.2 x - Rest.vacuum u p.2 x‖ ≤ r := by
    rw [Prod.norm_def]
    refine max_le (by simp [data,Rest.vacuum,hr]) ?_
    simp only [data,Rest.vacuum,Prod.snd_sub,sub_zero]
    refine (pi_norm_le_iff_of_nonneg hr).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hr).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    exact hv x i j
  rw [map_mul,abs_mul,Rest.chart_gap hb.1 hb.2]
  exact (mul_le_mul (hw x) ((hp x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx hK.le) (sq_nonneg _))) (abs_nonneg _)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem rest_small (b : Gauge u) (he : 0 < ε) :
    ∀ᶠ p in 𝓝 (diagonal s),
      |movingRest b p.1 p.2| ≤ ε * M (displacement p.1 p.2)^2 := by
  obtain ⟨K,hK,h⟩ := rest_momentum b
  have hr : 0 < ε/K := by positivity
  filter_upwards [h,(continuous_snd.tendsto (diagonal s)).eventually (P_small u hr)] with p hp hv
  simpa only [mul_div_cancel₀ ε hK.ne'] using hp _ hr.le hv

/-- At a fixed displacement the only dependence on the endpoints is through
the reference. The secant therefore costs the distance of the references. -/
theorem rest_diff (b : Gauge u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s),
      displacement p.1.1 p.1.2 = displacement p.2.1 p.2.2 →
      |movingRest b p.1.1 p.1.2 - movingRest b p.2.1 p.2.2| ≤
        C * ‖p.1.2 - p.2.2‖ * M (displacement p.2.1 p.2.2)^2 := by
  obtain ⟨K,r,hK,hr,hg⟩ := Taylor.gap_lip Taylor.kinetic_center
  obtain ⟨A,hA,hL⟩ := Taylor.data_lip u
  obtain ⟨D,hD,hD'⟩ := field_lip (joint_mass b)
  obtain ⟨B,hB,hB'⟩ := Rest.gap_unit u
  let o := (diagonal s,diagonal s)
  have ht : Tendsto (fun p : Duo × Duo => (p.1.2,p.2.2)) (𝓝 o) (𝓝 (diagonal s)) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.prodMk_nhds
      (continuous_snd.comp continuous_snd).continuousAt.tendsto
  have hv := Taylor.data_small u hr
  have hy := u.near.prod_nhds u.near
  refine ⟨2*K*A+D*B,by positivity,?_⟩
  filter_upwards [hy.prod_nhds hy,ht.eventually hL,ht.eventually hD',
    ht.eventually (hv.prod_nhds hv),ht.eventually ((Rest.mass_abs b).prod_nhds (Rest.mass_abs b)),
    (continuous_snd.tendsto o).eventually (Rest.step_small u hr),
    (continuous_snd.tendsto o).eventually hB'] with p hb hA' hD'' hd hm hh hE he
  rw [movingRest,movingRest,← map_sub]
  apply Rest.avg_step (by positivity)
  intro x
  rw [map_sub,map_mul,map_mul,Rest.chart_gap hb.1.1 hb.1.2,Rest.chart_gap hb.2.1 hb.2.2,he]
  let y := step (displacement p.2.1 p.2.2) x
  let v := data u p.1.2 x
  let v' := data u p.2.2 x
  let m := eval x (mass b p.1.2)
  let m' := eval x (mass b p.2.2)
  let H := ‖p.1.2 - p.2.2‖
  have hx : |gap kinetic v y - gap kinetic v' y| ≤ K * (A * H) * ‖y‖^2 :=
    (hg v v' y (hd.1 x) (hd.2 x) (hh x)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA' x) hK.le) (sq_nonneg _))
  have h₁ : |m * (gap kinetic v y - gap kinetic v' y)| ≤ 2 * (K * (A * H) * ‖y‖^2) := by
    rw [abs_mul]
    exact mul_le_mul (hm.1 x) hx (abs_nonneg _) (by norm_num)
  have h₂ : |(m-m') * gap kinetic v' y| ≤ (D*H) * (B*‖y‖^2) := by
    have hw := hD'' x
    rw [map_sub] at hw
    rw [abs_mul]
    exact mul_le_mul hw (hE x) (abs_nonneg _) (by positivity)
  change |m * gap kinetic v y - m' * gap kinetic v' y| ≤ (2*K*A+D*B)*H*‖y‖^2
  rw [show m * gap kinetic v y - m' * gap kinetic v' y =
    m * (gap kinetic v y - gap kinetic v' y) + (m-m') * gap kinetic v' y from by ring]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

#print axioms mass_near
#print axioms Rest.gap_bound
#print axioms Rest.gap_unit
#print axioms rest_momentum
#print axioms rest_small
#print axioms rest_diff
end ADM.Quantum.Motion.Moving
