import HJUVRotation

/-! # Ultraviolet comparison along arbitrary samples

For either sign of i, convergence of the normalized amplitude to that
sign is equivalent to convergence of the cubic data to the same value.
Both the frequency and the data may vary with the sample.
-/
noncomputable section
namespace ADM.Quantum.HJ.Riccati
open Filter Set
open scoped Topology Real
set_option maxHeartbeats 620000

def scaled (d : ℂ) (z : ℝ) : ℂ := y d z / (z:ℂ)

private theorem correction (d : ℂ) (z : ℝ) (hz : z ≠ 0) (hu : u d z ≠ 0) :
    1 - scaled d z * (z:ℂ)⁻¹ = -(z:ℂ) * B d z / u d z := by
  have h := Complex.ofReal_ne_zero.mpr hz
  rw [scaled, y]
  field_simp
  rw [u]
  ring

private theorem relation (d : ℂ) (z : ℝ) (hz : z ≠ 0) (hu : u d z ≠ 0) (hb : B d z ≠ 0) :
    turn d z * (1 - scaled d z * (z:ℂ)⁻¹) = scaled d z ∧
      scaled d z * (1 + turn d z * (z:ℂ)⁻¹) = turn d z := by
  have e : turn d z * (1 - scaled d z * (z:ℂ)⁻¹) = scaled d z := by
    have h := Complex.ofReal_ne_zero.mpr hz
    rw [correction d z hz hu, turn, scaled, y]
    field_simp
  exact ⟨e, by linear_combination -e⟩

variable {ι : Type*} {l : Filter ι} {z : ι → ℝ} {d : ι → ℂ} {a : ℂ}

private theorem tends_small (hz : Tendsto z l atTop) {w : ι → ℂ} (hw : Tendsto w l (𝓝 a)) :
    Tendsto (fun j => w j * (z j : ℂ)⁻¹) l (𝓝 0) := by
  simpa only [Function.comp_apply, Complex.ofReal_inv, Complex.ofReal_zero, mul_zero] using
    hw.mul (tendsto_inv_atTop_zero.comp hz).ofReal

/-- If the amplitude has a finite limit and is eventually defined, then
so is the auxiliary rotation and its limit is unchanged. -/
theorem to_turn (hz : Tendsto z l atTop) (hu : ∀ᶠ j in l, u (d j) (z j) ≠ 0)
    (hv : Tendsto (fun j => scaled (d j) (z j)) l (𝓝 a)) :
    Tendsto (fun j => turn (d j) (z j)) l (𝓝 a) ∧
    ∀ᶠ j in l, B (d j) (z j) ≠ 0 := by
  have t := (tends_small hz hv).const_sub 1
  rw [sub_zero] at t
  have he := t.eventually_ne one_ne_zero
  have hp := hz.eventually (eventually_gt_atTop 0)
  have hb : ∀ᶠ j in l, B (d j) (z j) ≠ 0 := by
    filter_upwards [he, hp, hu] with j h hj hu'
    intro e
    rw [correction _ _ hj.ne' hu', e, mul_zero, zero_div] at h
    exact h rfl
  refine ⟨?_,hb⟩
  have r := hv.div t one_ne_zero
  rw [div_one] at r
  refine r.congr' ?_
  filter_upwards [he, hp, hu, hb] with j h hj hu' hb'
  exact ((eq_div_iff h).mpr (relation _ _ hj.ne' hu' hb').1).symm

theorem from_turn (hz : Tendsto z l atTop) (hu : ∀ᶠ j in l, u (d j) (z j) ≠ 0)
    (hb : ∀ᶠ j in l, B (d j) (z j) ≠ 0)
    (hv : Tendsto (fun j => turn (d j) (z j)) l (𝓝 a)) :
    Tendsto (fun j => scaled (d j) (z j)) l (𝓝 a) := by
  have t := (tends_small hz hv).const_add 1
  rw [add_zero] at t
  have r := hv.div t one_ne_zero
  rw [div_one] at r
  refine r.congr' ?_
  filter_upwards [t.eventually_ne one_ne_zero, hz.eventually (eventually_gt_atTop 0),
    hu, hb] with j h hj hu' hb'
  exact ((eq_div_iff h).mpr (relation _ _ hj.ne' hu' hb').2).symm

private theorem comparison {f g : ι → ℂ} (hf : Tendsto f l (𝓝 a))
    (h : ∀ᶠ j in l, ‖f j-a‖ ≤ 1/2 → ‖g j-a‖ ≤ 2*‖f j-a‖) :
    Tendsto g l (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hf ⊢
  have r := hf.const_mul 2
  rw [mul_zero] at r
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ r
  filter_upwards [h, hf.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
    with j hj hj'
  exact hj (le_of_lt hj')

/-- No positivity or regularity assumption on the data. In the forward
direction the nonzero limit already shows u is eventually nonzero. -/
theorem sampled_iff (ha : a^2 = -1) (hz : Tendsto z l atTop) :
    Tendsto (fun j => scaled (d j) (z j)) l (𝓝 a) ↔ Tendsto d l (𝓝 a) := by
  have hn := roots_nonreal ha
  constructor
  · intro h
    have ha0 : a ≠ 0 := fun e => hn (by rw [e, Complex.zero_im])
    have hu : ∀ᶠ j in l, u (d j) (z j) ≠ 0 := by
      filter_upwards [h.eventually_ne ha0] with j hj
      intro e
      rw [scaled, y, e, div_zero, zero_div] at hj
      exact hj rfl
    obtain ⟨hr,hb⟩ := to_turn hz hu h
    apply comparison hr
    exact hb.mono fun j hj => (turn_close ha _ _ hj).2
  · intro h
    have hd : ∀ᶠ j in l, (d j).im ≠ 0 :=
      (Complex.continuous_im.continuousAt.tendsto.comp h).eventually_ne hn
    have hb := hd.mono fun j hj => B_nonreal _ (z j) hj
    apply from_turn hz (hd.mono fun j hj => nonreal_ne _ _ hj) hb
    exact comparison h (hb.mono fun j hj => (turn_close ha _ _ hj).1)

theorem sampled_positive (hz : Tendsto z l atTop) :
    Tendsto (fun j => y (d j) (z j) / (z j : ℂ)) l (𝓝 Complex.I) ↔
      Tendsto d l (𝓝 Complex.I) := sampled_iff Complex.I_sq hz

#print axioms to_turn
#print axioms from_turn
#print axioms sampled_iff
#print axioms sampled_positive
end ADM.Quantum.HJ.Riccati
