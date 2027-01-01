import GowdyTomography

/-! # Unequal group delays in the standing-momentum column

The second column has angular derivative proportional to (−1,energy)
in the two endpoints. Its energy changes strictly from unity, whereas
the energies of high harmonics approach unity.
-/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Set
abbrev Point := Endpoints.Tomography.Point

/-- Energy of the pure momentum launch, with vacuum frequency units. -/
def delay (i : ℕ) (s t : ℝ) : ℝ :=
  UV.energy (launch (freq i) s 0 1) t

theorem delay_eq (i : ℕ) (s t : ℝ) :
    delay i s t = (scaled (freq i) s t).d ^ 2 +
      (1 + excess (freq i) t) * (scaled (freq i) s t).b ^ 2 := by
  unfold delay UV.energy scaled
  dsimp
  ring

private theorem strict_drop {k a b s : ℝ} (hk : 0 < k) (hs : 0 < s)
    (ha : 0 < a) (hab : a < b) :
    UV.energy (launch k s 0 1) a ≠ UV.energy (launch k s 0 1) b := by
  let f := launch k s 0 1
  intro he
  have hc : ∀ t ∈ Ioo a b, UV.energy f t = UV.energy f a := by
    intro t ht
    have hp := ha.trans ht.1
    refine le_antisymm (energy_decreases f hk ha hp ht.1.le) ?_
    change UV.energy f a = UV.energy f b at he
    rw [he]
    exact energy_decreases f hk hp (ha.trans hab) ht.2.le
  have hz : ∀ t ∈ Ioo a b, y f t = 0 := by
    intro t ht
    have hp := ha.trans ht.1
    have hd := (energy_deriv f hk hp).unique
      ((hasDerivAt_const t (UV.energy f a)).congr_of_eventuallyEq
        (show UV.energy f =ᶠ[𝓝 t] fun _ => UV.energy f a from
          (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono hc))
    have hq := (div_eq_zero_iff.mp (neg_eq_zero.mp hd)).resolve_right (by positivity)
    exact sq_eq_zero_iff.mp hq
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hab
  have hp := ha.trans ht.1
  have hv := (y_deriv_k f hk hp).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (show y f =ᶠ[𝓝 t] fun _ => 0 from (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono hz))
  have hD := scaled_det hk hs hp
  change (scaled k s t).a * v f t - y f t * (scaled k s t).c = 1 at hD
  rw [hz t ht, (mul_eq_zero.mp hv).resolve_left hk.ne'] at hD
  norm_num at hD

theorem delay_ne (i : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) :
    delay i s t ≠ 1 := by
  have hi : delay i s s = 1 := by
    unfold delay UV.energy
    rw [(launch_data (freq_pos i) hs 0 1).1, (launch_data (freq_pos i) hs 0 1).2]
    ring
  rw [← hi]
  rcases lt_or_gt_of_ne hne with h|h
  · exact (strict_drop (freq_pos i) hs hs h).symm
  · exact strict_drop (freq_pos i) hs ht h

theorem delay_limit {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun i => delay i s t) atTop (𝓝 1) := by
  have hp := position_limit ht hs
  have h := hp.add ((summable_excess t).tendsto_atTop_zero.mul hp)
  rw [zero_mul,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hp h ?_ ?_
  · intro i
    simp only [delay_eq, scaled_reverse (freq_pos i) hs ht,Step.position, Step.adj, neg_sq]
    nlinarith only [mul_nonneg (excess_nonneg (freq i) t)
      (sq_nonneg (scaled (freq i) s t).b)]
  · intro i
    simp only [delay_eq, scaled_reverse (freq_pos i) hs ht,Step.position, Step.adj, neg_sq]
    nlinarith only [mul_nonneg (excess_nonneg (freq i) t)
      (sq_nonneg (scaled (freq i) s t).d)]

theorem distinct_delay {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) :
    ∃ j : ℕ, delay 0 s t ≠ delay j s t := by
  by_contra! he
  exact delay_ne 0 hs ht hne (tendsto_nhds_unique
    (show Tendsto (fun j => delay j s t) atTop (𝓝 (delay 0 s t)) from tendsto_const_nhds.congr he) (delay_limit hs ht))

#print axioms distinct_delay

end ADM.Gowdy.Single
