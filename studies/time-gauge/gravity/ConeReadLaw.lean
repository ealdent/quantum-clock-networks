import ConeSignPacket
import ConeEnergyComparison

/-! # Continuity of threshold probabilities in log volume

On each bounded logarithmic time window, finite propagation allows
the two integrals defining a normalized probability to be replaced
by integrals on fixed compact intervals. -/
noncomputable section
namespace ADM.Cone.Volume.Read
open KG MeasureTheory Set Filter
open scoped Topology Interval
set_option maxHeartbeats 950000

def law (Ψ : Field) (s r : ℝ) := tail (slice Ψ (Real.exp s)) r

variable {g : ℝ → ℂ} {Ψ : Field} {v κ q : ℝ}

private theorem finite_tail {f : ℝ → ℝ} (hf : Integrable f)
    {r R : ℝ} (hr : r ≤ R) (hz : ∀ x : ℝ, R < x → f x = 0) :
    (∫ x in r..R, f x) = ∫ x in Ioi r, f x := by
  have hd : Disjoint (Ioc r R) (Ioi R) :=
    disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2) hy
  have h := setIntegral_union hd measurableSet_Ioi hf.integrableOn hf.integrableOn
  rw [Ioc_union_Ioi_eq_Ioi hr, setIntegral_eq_zero_of_forall_eq_zero (t := Ioi R) (f := f) (μ := volume) hz, add_zero] at h
  rw [intervalIntegral.integral_of_le hr]
  exact h.symm

theorem law_continuous (hv : 0 < v) (hg : ContDiff ℝ 2 g)
    (sg : HasCompactSupport g) (hne : g ≠ 0)
    (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ) (r : ℝ) :
    Continuous (fun s => law Ψ s r) := by
  let D := fun p : ℝ × ℝ => ‖slice Ψ (Real.exp p.1) p.2‖ ^ 2
  have h := (evolve_selected hv.ne' (U_c1 κ q) κ hg sg).1
  have he (s x : ℝ) : slice Ψ (Real.exp s) x =
      (Real.exp (s/2) : ℂ) * evolve v (U κ q) κ g (s,x) := by
    rw [slice_data hv.ne' hg hp hi (Real.exp_pos _), Real.log_exp]
  have hc : Continuous D := by
    unfold D
    simp_rw [he]
    exact ((Complex.continuous_ofReal.comp
      ((continuous_fst.div_const 2).rexp)).mul h.smooth.continuous).norm.pow 2
  apply continuous_iff_continuousAt.mpr
  intro s
  obtain ⟨A,hA⟩ := h.support (|s|+1)
  let R := max r (A+1)
  have hr : r ≤ R := le_max_left _ _
  have hR : A < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hz (u : ℝ) (hu : |u| < |s|+1) (x : ℝ) (hx : R ≤ |x|) :
      D (u,x) = 0 := by
    simp only [D, he, hA u x hu.le (hR.trans_le hx), mul_zero, norm_zero]
    norm_num
  have hm : ContinuousAt (fun u => mass (slice Ψ (Real.exp u))) s := by
    have hc' : Continuous (fun u => ∫ x in -R..R, D (u,x)) :=
      Energy.moving_cont hc continuous_const continuous_const
    apply hc'.continuousAt.congr
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (show |s| < |s|+1 by linarith))] with u hu
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    have hx' := abs_lt.mp (lt_of_not_ge fun h => hx (hz u hu x h))
    exact ⟨hx'.1,hx'.2.le⟩
  have hn : ContinuousAt (fun u => ∫ x in Ioi r, D (u,x)) s := by
    have hc' : Continuous (fun u => ∫ x in r..R, D (u,x)) :=
      Energy.moving_cont hc continuous_const continuous_const
    apply hc'.continuousAt.congr
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (show |s| < |s|+1 by linarith))] with u hu
    obtain ⟨h1,h2⟩ := slice_regular hv.ne' hg sg hp hi (Real.exp_pos u)
    exact finite_tail (norm_integrable h1 h2) hr
      fun x hx => hz u hu x (hx.le.trans (le_abs_self x))
  obtain ⟨h1,h2⟩ := slice_regular hv.ne' hg sg hp hi (Real.exp_pos s)
  have hb := slice_edge hv.ne' hg (RightEdge.of_compact sg hne) hp hi (Real.exp_pos s)
  exact hn.div hm (mass_pos h1 h2 hb).ne'

theorem rational_separates (hv : 0 < v) (hq : 0 ≤ q)
    (hg : ContDiff ℝ 2 g) (sg : HasCompactSupport g) (hne : g ≠ 0)
    (hpos : Sign.Positive g) (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ)
    {s t : ℝ} (h : s ≠ t) : ∃ r : ℚ, law Ψ s r ≠ law Ψ t r := by
  have hc (u : ℝ) : Continuous (law Ψ u) := by
    obtain ⟨h1,h2⟩ := slice_regular hv.ne' hg sg hp hi (Real.exp_pos u)
    exact continuous_iff_continuousAt.mpr fun x => (tail_deriv h1 h2 x).continuousAt
  by_contra! he
  have e := Rat.denseRange_cast.equalizer (hc s) (hc t) (funext he)
  exact h (Real.exp_injective
    (tail_injective hv hq hg sg hne hpos hp hi (Real.exp_pos s) (Real.exp_pos t) e))

#print axioms law_continuous
#print axioms rational_separates
end ADM.Cone.Volume.Read
