import ModularTime.AreaSlab
import ModularTime.AreaDefect

/-! The next WKB iterate gives a near-conserved excess on every compact
interval of positive areas. This is uniform in the physical history. -/
noncomputable section
namespace ModularTime.Gowdy.WKB
open Real Set Filter Moments
open scoped Topology
set_option maxHeartbeats 1000000

variable {s t z p : ℝ}

def state (w : Waves) (z : ℝ) : Cov.Family := fun i => moment (w i) z

def lossAt (n : ℕ) (w : Waves) (z : ℝ) (i : ℕ) :=
  (family (iter n) z i).loss (state w z i)

def regularAt (p : ℝ) (n : ℕ) (w : Waves) (z : ℝ) := budget p (lossAt n w z)

theorem nonnegative (n : ℕ) (w : Waves) (hz : 0 < z) (i : ℕ) :
    0 ≤ lossAt n w z i := Cov.nonneg (family_ground _ _ _) (physical _ hz)

theorem loss_eq (n : ℕ) (w : Waves) (z : ℝ) (i : ℕ)
    (hi : 0 < iter n (tick i/z)) :
    lossAt n w z i = energy (iter n) (w i) z := by
  simp only [lossAt,state,family,if_pos hi,energy,localRef]

theorem variation (n : ℕ) (hs : 0 < s) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ w : Waves,
      |lossAt (n+1) w t i - lossAt (n+1) w s i| ≤
        C*tick i*(lossAt (n+1) w s i+(tick i)^(2*order n)) := by
  obtain ⟨K,δ,hK,hδ,hu⟩ := regular n
  let a := min s t
  have ha : 0 < a := lt_min hs ht
  let B := K / a^(order n+2)
  have hB : 0 < B := by unfold B;positivity
  refine ⟨8*B*|t-s|,by positivity,?_⟩
  have hsmall := (small_tick.const_mul (4*B)).mul_const |t-s|
  simp only [mul_zero,zero_mul] at hsmall
  have htick := small_tick.div_const a
  simp only [zero_div] at htick
  filter_upwards [hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    htick.eventually (gt_mem_nhds hδ)] with i hi hi'
  intro w
  have hp := tick_pos i
  have hw (z : ℝ) (hz : z ∈ slab s t) : tick i/z ∈ Ioo (0:ℝ) δ := by
    have hza : a ≤ z := hz.1
    have hz0 := ha.trans_le hza
    exact ⟨by positivity,(div_le_div_of_nonneg_left hp.le ha hza).trans_lt hi'⟩
  have hf (z : ℝ) (hz : z ∈ slab s t) : 0 < iter (n+1) (tick i/z) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hu _ (hw z hz)).1
  have hd (z : ℝ) (hz : z ∈ slab s t) :=
    track_deriv (w i) (order n) (ha.trans_le hz.1) (hf z hz)
      (hu _ (hw z hz)).2.1 (hu _ (hw z hz)).2.2.1
  have hb (z : ℝ) (hz : z ∈ slab s t) :
      ‖drift (iter (n+1)) (w i) z‖ ≤
        4*B*tick i*track (iter (n+1)) (order n) (w i) z := by
    apply drift_bound (w i) (ha.trans_le hz.1) (tick_unit i) (hu _ (hw z hz)).1 hB.le
    refine (hu _ (hw z hz)).2.2.2.trans ?_
    have hza : a ≤ z := hz.1
    have hnn := (hw z hz).1.le
    calc
      _ ≤ K*(tick i/a)^(order n+2) := by gcongr
      _ = _ := by unfold B;rw [div_pow];ring
  have he := slab_variation hd (fun z hz => track_nonneg (w i) _ (ha.trans_le hz.1)
    (hf z hz)) hb (by positivity) hi.le
  rw [loss_eq _ _ _ _ (hf s (left_end s t)),loss_eq _ _ _ _ (hf t (right_end s t))]
  unfold track at he
  rw [add_sub_add_right_eq_sub] at he
  exact he.trans_eq (by ring)

theorem move_next (n : ℕ) (w : Waves) (hs : 0 < s) (ht : 0 < t)
    (hp : p+1 < ((2*order n:ℕ):ℝ))
    (h : regularAt p (n+1) w s) : regularAt p (n+1) w t := by
  obtain ⟨C,hC,hu⟩ := variation n hs ht
  have hd : budget p (fun i => (tick i)^(2*order n)) :=
    budget.power (C:=1) hp (fun i => by
      rw [one_mul,abs_of_pos (pow_pos (tick_pos i) _)])
  have hl := small_tick.const_mul C
  rw [mul_zero] at hl
  unfold regularAt budget at *
  refine Summable.of_norm_bounded_eventually_nat ((h.mul_left 2).add hd) ?_
  filter_upwards [hu,hl.eventually (gt_mem_nhds zero_lt_one)] with i hv hi
  have h₁ := (abs_le.mp (hv w)).2
  have h₂ := mul_le_of_le_one_left (add_nonneg (nonnegative (n+1) w hs i)
    (pow_pos (tick_pos i) (2*order n)).le) hi.le
  have h₃ : lossAt (n+1) w t i ≤ 2*lossAt (n+1) w s i+(tick i)^(2*order n) := by
    linarith only [h₁,h₂]
  have hpos := (rpow_pos_of_pos (tick_pos i) (-p)).le
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hpos (nonnegative (n+1) w ht i))]
  exact (mul_le_mul_of_nonneg_left h₃ hpos).trans_eq (by ring)

theorem next_profile (n : ℕ) (hz : 0 < z) :
    Cov.asymp (family (iter (n+1)) z) (family (iter n) z) (2*order n)
      ((coeff n)^2/z^(2*order n)) :=
  profile (iter_good n) (iter_good (n+1)) hz (order_pos n) (adjacent n)

theorem same_slice (n : ℕ) (w : Waves) (hz : 0 < z)
    (hp : p+1 < ((2*order n:ℕ):ℝ)) :
    regularAt p (n+1) w z ↔ regularAt p n w z := by
  have hd : 0 < 2*order n := Nat.mul_pos (by decide) (order_pos n)
  have hc := sq_pos_of_ne_zero (coeff_nonzero n)
  have h := next_profile n hz
  have hsmall := ((h.small hd).eventually (gt_mem_nhds zero_lt_one)).mono (fun _ a => a.le)
  apply (Cov.domains (family_ground _ _) (family_ground _ _)
    (fun i => physical (w i) hz) hsmall).1
  exact (budget.leading hd (by positivity)
    (fun i => Cov.nonneg (family_ground _ _ i) (family_ground _ _ i).phys) h).mpr hp

theorem propagate (n : ℕ) (w : Waves) (hs : 0 < s) (ht : 0 < t)
    (hp : p+1 < ((2*order n:ℕ):ℝ)) :
    regularAt p n w s ↔ regularAt p n w t :=
  (same_slice n w hs hp).symm.trans
    ((Iff.intro (move_next n w hs ht hp) (move_next n w ht hs hp)).trans (same_slice n w ht hp))

end ModularTime.Gowdy.WKB
