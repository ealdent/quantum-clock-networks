import EinsteinLoopContact

/-! # A uniform lower bound for all differentiated equal-time masses -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


variable {s t c : ℝ} {u f : ℝ → ℂ}

theorem coercive (hst : s ≤ t) (hc : c ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ {v : ℝ → ℂ}, Bump s t v →
      mass s t c v ≤ A * mass s t c (step c v) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn
    (path_smooth hc).continuous.continuousOn
  let B := |M| + 1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨4 * B^2,by positivity,?_⟩
  intro v hv
  let w := fun r => path c r * step c v r
  let z := fun r => conj (v r) * raise c w r
  have hd : Bump s t (step c v) := (hv.raise c).slope
  have hw : Bump s t w := path_mul hd hc
  have hz : Continuous z := (continuous_star.comp hv.regular.continuous).mul
    (hw.raise c).regular.continuous
  have hI := hz.intervalIntegrable s t (μ := MeasureTheory.volume)
  have he : (contact s t c v w).im = ∫ r in s..t, (z r).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hI).symm
  have hi : Continuous (fun r => 4 * (z r).im) :=
    continuous_const.mul (Complex.continuous_im.comp hz)
  have ha : Continuous (power c v) := power_cont hv.regular.continuous c
  have hb : Continuous (fun r => (4 * B^2) * power c (step c v) r) :=
    continuous_const.mul (power_cont hd.regular.continuous c)
  have le : ∀ r ∈ Icc s t,
      4 * (z r).im ≤ power c v r + (4 * B^2) * power c (step c v) r := by
    intro r hr
    have hn : ‖path c r‖ ≤ B :=
      (hM r hr).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
    calc
      _ ≤ 4 * ‖z r‖ := by gcongr; exact Complex.im_le_norm _
      _ = 4 * (‖v r‖ * (‖path c r‖ * ‖step c v r‖ * size c r)) := by
        simp only [z,w,raise,norm_mul,Complex.norm_conj,Complex.norm_real,
          Real.norm_eq_abs,abs_of_pos (size_pos c r)]
      _ ≤ 4 * (‖v r‖ * (B * ‖step c v r‖ * size c r)) := by
        have := size_pos c r
        gcongr
      _ ≤ _ := by
        unfold power
        nlinarith only [mul_nonneg (sq_nonneg (‖v r‖ - 2*B*‖step c v r‖)) (size_pos c r).le]
  have hl := intervalIntegral.integral_mono_on hst (hi.intervalIntegrable s t (μ:=MeasureTheory.volume))
    ((ha.add hb).intervalIntegrable _ _) le
  rw [intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,← he] at hl
  change 4 * (contact s t c v w).im ≤ mass s t c v + (4*B^2)*mass s t c (step c v) at hl
  have hm : mass s t c v = 2 * (contact s t c v w).im := mass_identity hv hc
  linarith

theorem mass_active (hu : Bump s t u) (ha : Active s t u) (c : ℝ) :
    0 < mass s t c u := by
  obtain ⟨r,hr,hne⟩ := ha
  refine intervalIntegral.integral_pos (hr.1.trans hr.2)
    (power_cont hu.regular.continuous c).continuousOn (fun x _ => power_nonneg _ _ _)
    ⟨r,Ioo_subset_Icc_self hr,?_⟩
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) (size_pos c r)

theorem Active.lt (ha : Active s t f) : s < t := by
  obtain ⟨_,⟨ha,hb⟩,_⟩ := ha
  exact ha.trans hb

theorem mass_jet_pos (hu : Bump s t u) (ha : Active s t u) (hc : c ≠ 0) (n : ℕ) :
    0 < mass s t c (jet c u n) := by
  obtain ⟨A,hA,h⟩ := coercive ha.lt.le hc
  induction n with
  | zero => exact mass_active hu ha c
  | succ n ih =>
    exact pos_of_mul_pos_right (ih.trans_le (h (jet_bump hu c n))) hA.le

theorem mass_jet_lower (h : Bump s t f) (hc : c ≠ 0) (ha : Active s t f) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g, C ≤ mass s t c (jet c (slow c f g) n) := by
  obtain ⟨A,hA,hv⟩ := coercive ha.lt.le hc
  induction n with
  | zero => exact ⟨_,mass_positive h.regular.continuous hc ha,mass_lower h hc ha.lt.le⟩
  | succ n ih =>
    obtain ⟨C,hC,hg⟩ := ih
    refine ⟨C/A,div_pos hC hA,fun g => (div_le_iff₀ hA).mpr ?_⟩
    rw [mul_comm]
    exact (hg g).trans (hv (jet_bump ((slow_control h hc).bump g) c n))

theorem Controlled.jet' {U : Profile} (h : Controlled s t U) (c : ℝ) (n : ℕ) :
    Controlled s t (fun g => jet c (U g) n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.derivative c

theorem mass_jet_upper (h : Bump s t f) (hc : c ≠ 0) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g, |mass s t c (jet c (slow c f g) n)| ≤ C := by
  have hv := (slow_control h hc).jet' c n
  obtain ⟨C,hC,hg⟩ := contact_bound hv hv c
  refine ⟨C+1,by positivity,fun g => ?_⟩
  have hh := hg g
  rw [contact_diag (hv.bump g).regular.continuous,Complex.norm_real,Real.norm_eq_abs] at hh
  exact hh.trans (le_add_of_nonneg_right zero_le_one)

#print axioms coercive
#print axioms mass_jet_pos
#print axioms mass_jet_lower
#print axioms mass_jet_upper
end ADM.Quantum.HJ.TensorCubic.Loop
