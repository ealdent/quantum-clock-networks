import ModularTime.AreaEarlyNicholson

/-! Small frequency-area limits, including the leading constants.
The real argument of power and response is log of the product. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter Topology
set_option maxHeartbeats 1350000

private theorem ratio_lower {f g f' g' : ℝ → ℝ} {c a : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hn : ∀ᶠ x in atBot, g' x < 0) (hi : Tendsto g atBot atTop)
    (hl : Tendsto (fun x => f' x/g' x) atBot (𝓝 c)) (ha : a < c) :
    ∀ᶠ x in atBot, a < f x/g x := by
  obtain ⟨k,hak,hkc⟩ := exists_between ha
  obtain ⟨b,hb⟩ := eventually_atBot.mp (hn.and (hl.eventually (lt_mem_nhds hkc)))
  let q := fun x => f x-k*g x
  have hq (x) : HasDerivAt q (f' x-k*g' x) x := (hf x).sub ((hg x).const_mul k)
  have hm : AntitoneOn q (Iic b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic b)
      (fun x _ => (hq x).continuousAt.continuousWithinAt)
      (fun x _ => (hq x).hasDerivWithinAt)
    intro x hx
    obtain ⟨h1,h2⟩ := hb x (mem_Iic.mp (interior_subset hx))
    exact sub_nonpos.mpr ((lt_div_iff_of_neg h1).mp h2).le
  have hz := (hi.const_div_atTop (q b)).eventually (lt_mem_nhds (sub_neg.mpr hak))
  filter_upwards [hz,eventually_le_atBot b,hi.eventually (eventually_gt_atTop 0)] with x hx hxb hxp
  have h := hm (mem_Iic.mpr hxb) (mem_Iic.mpr le_rfl) hxb
  rw [lt_div_iff₀ hxp] at hx ⊢
  unfold q at h hx
  linarith only [hx,h]

theorem tail_ratio {f g f' g' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hn : ∀ᶠ x in atBot, g' x < 0) (hi : Tendsto g atBot atTop)
    (hl : Tendsto (fun x => f' x/g' x) atBot (𝓝 c)) :
    Tendsto (fun x => f x/g x) atBot (𝓝 c) := by
  refine tendsto_order.mpr ⟨fun _ h => ratio_lower hf hg hn hi hl h,?_⟩
  intro a ha
  have he : Tendsto (fun x => -f' x/g' x) atBot (𝓝 (-c)) := by
    simpa only [neg_div] using hl.neg
  simpa only [Pi.neg_apply,neg_div,neg_lt_neg_iff] using
    ratio_lower (fun x => (hf x).neg) hg hn hi he (neg_lt_neg ha)

theorem slope_limit : Tendsto (fun x => rawSlope (exp x)) atBot (𝓝 (2/π)) := by
  rw [← slope_zero]
  exact (slope_cont.tendsto 0).comp tendsto_exp_atBot

theorem response_limit : Tendsto (fun x => response x/(-x)) atBot (𝓝 (2/π)) := by
  apply tail_ratio response_deriv (fun x => (hasDerivAt_id' x).neg)
    (Eventually.of_forall fun x => neg_one_lt_zero) tendsto_neg_atBot_atTop
  simpa using slope_limit

theorem raw_power_deriv (u : ℝ) :
    HasDerivAt (fun x => power x/exp x) (-2*response u) u := by
  convert (power_deriv u).div (hasDerivAt_exp u) (exp_pos u).ne' using 1
  field_simp
  ring

theorem raw_power_limit : Tendsto (fun x => (power x/exp x)/x^2) atBot (𝓝 (2/π)) := by
  have hg (x : ℝ) : HasDerivAt (fun t => t^2) (2*x) x := by
    simpa using (hasDerivAt_id' x).pow 2
  have hi : Tendsto (fun x : ℝ => x^2) atBot atTop := by
    simpa only [Function.comp_def,neg_sq] using
      (tendsto_pow_atTop (show 2 ≠ (0:ℕ) by decide)).comp
        (tendsto_neg_atBot_atTop (G:=ℝ))
  apply tail_ratio raw_power_deriv hg _ hi
  · convert response_limit using 1
    ext x
    rw [neg_mul,neg_div,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),div_neg]
  filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
  linarith

end ModularTime.Gowdy.Early
