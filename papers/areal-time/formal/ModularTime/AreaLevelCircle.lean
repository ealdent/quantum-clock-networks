import ModularTime.AreaBandOne

/-! Every polynomial angle law gives positive mass to arcs close to any
specified antipode. This includes centers spanning the cut. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Level
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Angles Spectral
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {q : ℕ}

theorem antipode_arc (m : ℝ) {r : ℝ} (hr : -1 < r) :
    (Ioo (-π) π ∩ {t : ℝ | cos (t+m) < r}).Nonempty := by
  have hp : 0 < 2*π := by positivity
  let x := toIcoMod hp (-π) (π-m)
  have hx : x ∈ closure (Ioo (-π) π) := by
    rw [closure_Ioo (by linarith [pi_pos] : -π ≠ π)]
    have h := toIcoMod_mem_Ico hp (-π) (π-m)
    exact ⟨h.1,by dsimp [x]; linarith only [h.2]⟩
  have he : cos (x+m) = -1 := by
    apply cos_eq_neg_one_iff.mpr
    refine ⟨-toIcoDiv hp (-π) (π-m),?_⟩
    unfold x
    rw [← self_sub_toIcoDiv_zsmul hp,zsmul_eq_mul,Int.cast_neg]
    ring
  have ho : IsOpen {t : ℝ | cos (t+m) < r} := isOpen_lt (by fun_prop) continuous_const
  exact (mem_closure_iff.mp hx _ ho (show cos (x+m) < r by rwa [he])).mono
    (by intro x hi; exact ⟨hi.2,hi.1⟩)

theorem law_open (v : Fin q → E) (hv : ∑ j, ‖v j‖^2=1)
    {s : Set ℝ} (hs : IsOpen s) (hn : (Ioo (-π) π ∩ s).Nonempty) :
    0 < law v s := by
  obtain ⟨t,ht,ht'⟩ := exists_wave v hv (isOpen_Ioo.inter hs) hn
  let a := (Ioo (-π) π ∩ s) ∩ {t : ℝ | 0 < ‖series 0 v t‖^2}
  have ha : IsOpen a := (isOpen_Ioo.inter hs).inter
    (isOpen_lt continuous_const ((series_cont 0 v).norm.pow 2))
  have hp := open_circle_mass ha ⟨t,ht,ht'⟩ (fun _ h => h.1.1)
  apply pos_iff_ne_zero.mpr
  rw [ne_eq,law,withDensity_apply_eq_zero (wave_meas v)]
  intro hz
  apply hp.ne'
  refine measure_mono_null ?_ hz
  intro x hx
  exact ⟨(ENNReal.ofReal_pos.mpr hx.2).ne',hx.1.2⟩

theorem law_gap (v : Fin q → E) (hv : ∑ j, ‖v j‖^2=1)
    (m : ℝ) {d : ℝ} (hd : 0 ≤ d) (hu : d < 4*π) :
    0 < law v {t | cos (t+m/4) < cos (d/4)} := by
  apply law_open v hv (isOpen_lt (by fun_prop) continuous_const)
  apply antipode_arc
  rw [← cos_pi]
  exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl (by linarith)

end ModularTime.Gowdy.HistoryReader.Level
