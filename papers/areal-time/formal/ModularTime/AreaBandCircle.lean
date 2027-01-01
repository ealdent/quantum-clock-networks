import ModularTime.AreaBandDensity

/-! The angular probability measure has support arbitrarily close to the cut.
The edge constraint follows for every number of allowed ticks. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Spectral
open Real Set MeasureTheory Marks
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Read Angles Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {q : ℕ}

def wave (v : Fin q → E) (t : ℝ) := ENNReal.ofReal (‖series 0 v t‖^2)

def law (v : Fin q → E) := circle.withDensity (wave v)

theorem wave_meas (v : Fin q → E) : Measurable (wave v) :=
  ((series_cont 0 v).norm.pow 2).measurable.ennreal_ofReal

theorem open_circle_mass {s : Set ℝ} (hs : IsOpen s) (hn : s.Nonempty)
    (hi : s ⊆ Ioo (-π) π) : 0 < circle s := by
  rw [circle,Measure.smul_apply,Measure.restrict_apply hs.measurableSet,
    inter_eq_left.mpr (hi.trans Ioo_subset_Ioc_self),smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (hs.measure_pos volume hn).ne'

theorem beyond (s : ℝ) (hs : s < π^2) :
    (Ioo (-π) π ∩ {t : ℝ | s<t^2}).Nonempty := by
  have h₀ : √s < π := (sqrt_lt' pi_pos).mpr hs
  obtain ⟨t,ht,ht'⟩ := exists_between h₀
  have hp := (sqrt_nonneg s).trans_lt ht
  refine ⟨t,⟨by linarith [pi_pos],ht'⟩,?_⟩
  exact (sqrt_lt' hp).mp ht

theorem law_reaches (v : Fin q → E) (hv : ∑ j, ‖v j‖^2=1) :
    Reaches (law v) id π := by
  intro s hs
  let u := Ioo (-π) π ∩ {t : ℝ | s<t^2}
  have hu : IsOpen u := isOpen_Ioo.inter (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨t,ht,ht'⟩ := exists_wave v hv hu (beyond s hs)
  let v' := u ∩ {t : ℝ | 0 < ‖series 0 v t‖^2}
  have hv' : IsOpen v' := hu.inter
    (isOpen_lt continuous_const ((series_cont 0 v).norm.pow 2))
  have hpos := open_circle_mass hv' ⟨t,ht,ht'⟩ (fun _ h => h.1.1)
  apply pos_iff_ne_zero.mpr
  rw [ne_eq,law,withDensity_apply_eq_zero (wave_meas v)]
  intro hz
  apply hpos.ne'
  refine measure_mono_null ?_ hz
  intro x hx
  exact ⟨(ENNReal.ofReal_pos.mpr hx.2).ne',hx.1.2⟩

theorem polynomial_ceiling (v : Fin q → E) (hv : ∑ j, ‖v j‖^2=1)
    {x c r : ℝ} (hr : 0 ≤ r) (ha : ∀ᵐ t ∂law v, allowed x t)
    (he : ∀ᵐ t ∂law v, price x t+r ≤ c) :
    4*π ≤ c ∧ (c=4*π → x=2*π ∧ r=0) := by
  have hs := law_reaches v hv
  exact support_peak (E := fun _ => c) hs pi_pos (radius_pos hs pi_pos ha) hr he
    (Eventually.of_forall fun _ => le_rfl)

end ModularTime.Gowdy.HistoryReader.Spectral
