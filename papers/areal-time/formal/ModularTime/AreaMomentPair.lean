import ModularTime.AreaMomentWidth

/-! The extremal pair is a partial movement of the observed signal,
followed by a random interchange. The cost is the parallel sum of
the two distances raised to the occupation exponent. -/
noncomputable section
namespace ModularTime.Gowdy.Moment
open Real Set
set_option maxHeartbeats 1700000
variable {a z : ℝ}

def prob (a z : ℝ) := z^a/plus a z
def risk (a z : ℝ) := prob a z*(1-prob a z)
def load (a z : ℝ) := (1-prob a z)*z^(1+a)+prob a z*(1-z)^(1+a)

theorem prob_range (ha : 0 < a) (hz : z ∈ Ioo (0:ℝ) (1/2)) :
    prob a z ∈ Ioo (0:ℝ) (1/2) := by
  have hp := plus_pos a hz
  have h := rpow_lt_rpow hz.1.le (sides hz).2 ha
  refine ⟨div_pos (rpow_pos_of_pos hz.1 a) hp,?_⟩
  rw [prob,div_lt_iff₀ hp,plus]
  linarith only [h]

theorem load_formula (hz : z ∈ Ioo (0:ℝ) (1/2)) (a : ℝ) :
    load a z = z^a*(1-z)^a/plus a z := by
  have h := plus_pos a hz
  rw [load,prob,rpow_add hz.1,rpow_add (sides hz).1,rpow_one,rpow_one]
  field_simp
  unfold plus
  ring

theorem at_signal (ha : 0 < a) (hz : z ∈ Ioo (0:ℝ) (1/2)) :
    prob a z = (1-slope a z*gap (1+a) z)/2 := by
  have h1 := plus_pos a hz
  have h2 := gap_pos (add_pos one_pos ha) hz
  rw [prob,slope]
  field_simp
  unfold plus gap
  ring

theorem supporting_cost (ha : 0 < a) (hz : z ∈ Ioo (0:ℝ) (1/2)) :
    offset a (slope a z) z+slope a z*load a z = risk a z := by
  rw [load,risk,at_signal ha hz,offset,plus,gap]
  ring

theorem signal_exists (ha : 0 < a) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) ((1/2:ℝ)^(1+a))) :
    ∃ z ∈ Ioo (0:ℝ) (1/2), load a z = w := by
  have ha' := add_pos one_pos ha
  have h0 : load a 0 = 0 := by
    simp [load,prob,zero_rpow ha.ne',zero_rpow ha'.ne']
  have h1 : load a (1/2) = (1/2:ℝ)^(1+a) := by
    rw [load,show (1:ℝ)-1/2 = 1/2 by norm_num]
    ring
  have hc : ContinuousOn (load a) (Icc 0 (1/2)) := by
    apply continuousOn_of_forall_continuousAt
    intro x hx
    have hp : 0 < plus a x :=
      add_pos_of_pos_of_nonneg (rpow_pos_of_pos (show 0 < 1-x by linarith only [hx.2]) a)
        (rpow_nonneg hx.1 _)
    have he : ContinuousAt (plus a) x := by unfold plus; fun_prop (disch := positivity)
    have hi : ContinuousAt (prob a) x :=
      ContinuousAt.div (by fun_prop (disch := positivity)) he hp.ne'
    unfold load
    fun_prop (disch := positivity)
  obtain ⟨z,hz,h⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2)
    hc (show w ∈ Icc (load a 0) (load a (1/2)) by rw [h0,h1]; exact Ioo_subset_Icc_self hw)
  refine ⟨z,⟨lt_of_le_of_ne hz.1 ?_,lt_of_le_of_ne hz.2 ?_⟩,h⟩
  · intro h'
    rw [← h',h0] at h
    exact hw.1.ne h
  intro h'
  rw [h',h1] at h
  exact hw.2.ne' h

end ModularTime.Gowdy.Moment
