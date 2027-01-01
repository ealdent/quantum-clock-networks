import TorusGravitonSurveyMeterBase

/-! # One event bound with separate tolerances and noise scales -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open LatticeCharge (Site)
open AntiWick.Infinite (End)
open Sample (Hilbert ev raw)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

variable {n m l : ℕ} {x : Hilbert} {g : Tag → ℂ} {z δ η D B : ℝ} {S : Finset (Record l)}

/-- Two different polarizations encode the components of each complex point. -/
theorem primary_close {r : Record l} (hδ : 0 < δ)
    (h : ∀ j : Probe, |raw l (r (some j)) - (Edge.tap j.2 * g j.1).re| < δ/2) :
    dist (primary r) g < δ := by
  refine (dist_pi_lt_iff hδ).mpr fun j => ?_
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  have hr := h (j,0)
  have hi := h (j,1)
  simp [Edge.tap,Complex.mul_re] at hr hi
  simp only [Complex.sub_re,Complex.sub_im,primary]
  exact (add_lt_add hr hi).trans_eq (add_halves δ)

theorem primary_bound (hl : 0 < l) (hx : ‖x‖ = 1) (hδ : 0 < δ)
    (hD : ∀ j : Probe, ‖meter n m (some j) x - ((Edge.tap j.2 * g j.1).re:ℂ) • x‖^2 ≤ D)
    (hs : ∀ r ∈ S, δ ≤ dist (primary r) g) :
    ev x (ArrayMeter.event (meter n m) l S) ≤ (12*D + 12/(l:ℝ))/(δ/2)^2 := by
  let J := Finset.univ.image (@some Probe)
  let y : Option Probe → ℝ := fun q => q.elim 0 (fun j => (Edge.tap j.2 * g j.1).re)
  have hc : J.card = 12 := by
    rw [show J = Finset.univ.image (@some Probe) from rfl,
      Finset.card_image_of_injective _ (Option.some_injective Probe),Finset.card_univ]
    simp [Probe,Tag]
  have hmiss : ∀ r ∈ S, ∃ i ∈ J, δ/2 ≤ |raw l (r i) - y i| := by
    intro r hr
    by_contra! h
    exact (hs r hr).not_gt (primary_close hδ fun j => h (some j)
      (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  refine (ArrayMeter.subset_bound (meter_sa n m) (meter_norm n m) (meter_commute n m)
    hl hx y (half_pos hδ) J hmiss).trans ?_
  have he : ∑ i ∈ J, ‖meter n m i x - (y i:ℂ) • x‖^2 ≤ ∑ _i ∈ J, D := by
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact hD j
  rw [Finset.sum_const,hc,nsmul_eq_mul] at he
  rw [hc]
  norm_num only [Nat.cast_ofNat] at he ⊢
  exact div_le_div_of_nonneg_right (add_le_add he le_rfl) (sq_nonneg _)

/-- Exact second moment after amplification, with the same marginal as for
a standalone phase measurement. -/
theorem secondary_moment (n m : ℕ) (hl : 0 < l) (x : Hilbert) (z : ℝ) :
    ∑ r : Record l, (secondary m r - z)^2 * ArrayMeter.prob (meter n m) l x r =
      ‖(amplifier m:ℂ) • phaseMeter m x - (z:ℂ) • x‖^2 +
        (amplifier m)^2 * ((‖x‖^2 - ‖phaseMeter m x‖^2)/(l:ℝ)) :=
  (ArrayMeter.marginal_average (meter n m) l x none
    (fun k => (amplifier m * raw l k - z)^2)).trans
      (Joint.scaled_loss_eq (phaseMeter_sa m) hl x z (amplifier m))

theorem secondary_bound (n : ℕ) (hm : 0 < m) (hl : 0 < l) (hx : ‖x‖ = 1) (hη : 0 < η)
    (hB : ‖(amplifier m:ℂ) • phaseMeter m x - (z:ℂ) • x‖^2 ≤ B)
    (hs : ∀ r ∈ S, η ≤ |secondary m r - z|) :
    ev x (ArrayMeter.event (meter n m) l S) ≤ (B + (amplifier m)^2/(l:ℝ))/η^2 := by
  have hp := ArrayMeter.prob_nonneg (meter_sa n m) (meter_norm n m) (meter_commute n m) l x
  rw [le_div_iff₀ (by positivity : 0 < η^2),mul_comm,ArrayMeter.event_born,Finset.mul_sum]
  refine le_trans (b:=∑ r : Record l,
    (secondary m r - z)^2 * ArrayMeter.prob (meter n m) l x r) ?_ ?_
  · refine (Finset.sum_le_sum (s:=S) (g:=fun r =>
      (secondary m r - z)^2 * ArrayMeter.prob (meter n m) l x r) fun r hr =>
        mul_le_mul_of_nonneg_right ?_ (hp r)).trans ?_
    · simpa only [sq_abs] using pow_le_pow_left₀ hη.le (hs r hr) 2
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun r _ _ => mul_nonneg (sq_nonneg _) (hp r)
  rw [secondary_moment n m hl,hx,one_pow,← mul_div_assoc]
  refine add_le_add hB (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact mul_le_of_le_one_right (pow_nonneg (amp_pos hm).le _)
    (sub_le_self _ (sq_nonneg _))

/-- Any classical postprocessing whose bad event requires a miss in either
the six complex targets or the amplified real target obeys this risk bound. -/
theorem survey_bound {n m l : ℕ} {x : Hilbert} {g : Tag → ℂ} {z δ η D B : ℝ}
    (hm : 0 < m) (hl : 0 < l) (hx : ‖x‖ = 1) (hδ : 0 < δ) (hη : 0 < η)
    (hD : ∀ j : Probe, ‖meter n m (some j) x - ((Edge.tap j.2 * g j.1).re:ℂ) • x‖^2 ≤ D)
    (hB : ‖(amplifier m:ℂ) • phaseMeter m x - (z:ℂ) • x‖^2 ≤ B)
    {S : Finset (Record l)}
    (hs : ∀ r, dist (primary r) g < δ → |secondary m r - z| < η → r ∉ S) :
    ev x (ArrayMeter.event (meter n m) l S) ≤
      (12*D + 12/(l:ℝ))/(δ/2)^2 + (B + (amplifier m)^2/(l:ℝ))/η^2 := by
  let p (r : Record l) := δ ≤ dist (primary r) g
  have hp : ∀ r ∈ S.filter p, δ ≤ dist (primary r) g :=
    fun _ hr => (Finset.mem_filter.mp hr).2
  have hq : ∀ r ∈ S.filter (fun r => ¬p r), η ≤ |secondary m r - z| := by
    intro r hr
    obtain ⟨hr,hp'⟩ := Finset.mem_filter.mp hr
    exact le_of_not_gt fun h => hs r (lt_of_not_ge hp') h hr
  rw [ArrayMeter.event_born,← Finset.sum_filter_add_sum_filter_not S p]
  exact add_le_add
    ((ArrayMeter.event_born _ _ _ _).symm.trans_le (primary_bound hl hx hδ hD hp))
    ((ArrayMeter.event_born _ _ _ _).symm.trans_le (secondary_bound n hm hl hx hη hB hq))

#print axioms primary_close
#print axioms primary_bound
#print axioms secondary_moment
#print axioms secondary_bound
#print axioms survey_bound

end ADM.Quantum.Osgood.Pair.Survey
