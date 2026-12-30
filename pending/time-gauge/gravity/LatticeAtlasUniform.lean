import LatticeAtlasAtlas

/-! # Joint Fourier cost implies convergence in every spatial derivative
The directed set is all finite sets of sites ordered by inclusion. -/
noncomputable section
namespace ADM.Quantum.LatticeAtlas
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open LatticeChart
open scoped ContDiff
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open TensorForm (Index K vector amplitude)
open LatticeTT (pol)
variable {s c t : ℝ} {d : State}

open Set Contact

def SmoothLimit (F : Finset Site → R) (f : R) : Prop :=
  ∀ js : List I, ∀ ε : ℝ, 0 < ε → ∀ᶠ S in atTop, ∀ x : Point,
    |eval x (partials js (F S)) - eval x (partials js f)| < ε

private abbrev period := 2 * Real.pi
private def cellBox : Set Point := Icc 0 (fun _ => period)

/-- Every point has a single representative valid for all periodic fields. -/
private theorem representative (x : Point) : ∃ y ∈ cellBox, ∀ f : R, eval y f = eval x f := by
  obtain ⟨a, ha⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 0) 0).exists
  obtain ⟨b, hb⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 1) 0).exists
  obtain ⟨c, hc⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 2) 0).exists
  rw [zero_add] at ha hb hc
  let y := x - a • (period • axis 0) - b • (period • axis 1) - c • (period • axis 2)
  refine ⟨y, ?_, fun f => ?_⟩
  · have bounds (i : Fin 3) : y i ∈ Icc (0 : ℝ) period := by
      fin_cases i
      · simpa [y, axis, period, mul_comm] using Ico_subset_Icc_self ha
      · simpa [y, axis, period, mul_comm] using Ico_subset_Icc_self hb
      · simpa [y, axis, period, mul_comm] using Ico_subset_Icc_self hc
    exact ⟨fun i => (bounds i).1, fun i => (bounds i).2⟩
  · unfold y period
    exact ((periodic f 2).sub_zsmul_eq c).trans
      (((periodic f 1).sub_zsmul_eq b).trans ((periodic f 0).sub_zsmul_eq a))


private def profileAt (F : E → R) (p : E × Point) := eval p.2 (F p.1)

private theorem joint_dx {F : E × Point → ℝ} (h : ContDiff ℝ ∞ F) (s : E) (x : Point) (i : I) :
    HasDerivAt (fun u : ℝ => F (s,x+u • axis i)) (fderiv ℝ F (s,x) (0,axis i)) 0 := by
  have hx : HasDerivAt (fun u : ℝ => x+u • axis i) (axis i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add x
  have hd := ((h.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_const 0 s).prodMk hx)
  simpa only [Function.comp_def,zero_smul,add_zero] using hd

variable {F : E → R}

private theorem joint_d (h : ContDiff ℝ ∞ (profileAt F)) (i : I) :
    profileAt (fun s => chart.d i (F s)) = fun p => fderiv ℝ (profileAt F) p (0,axis i) := by
  funext p
  have d := (hasDerivAt_axis i (F p.1) p.2 0).unique (joint_dx h p.1 p.2 i)
  simpa only [zero_smul,add_zero] using d


private theorem jet_joint {r : ℝ} (h : Cost F r) (js : List I) :
    ContDiff ℝ ∞ (profileAt (fun w => partials js (F w))) := by
  induction js with
  | nil => exact h.smooth
  | cons i js ih =>
    change ContDiff ℝ ∞ (profileAt (fun w => chart.d i (partials js (F w))))
    rw [joint_d ih]
    exact (contDiff_infty_iff_fderiv.mp ih).2.clm_apply contDiff_const

theorem smooth_limit {r : ℝ} (h : Cost F r) {y : Finset Site → E} {w : E}
    (hy : Tendsto y atTop (𝓝 w)) : SmoothLimit (fun S => F (y S)) (F w) := by
  intro js ε hε
  let f := fun z => partials js (F z)
  have hc : Continuous (profileAt f) := (jet_joint h js).continuous
  let V := {p : E × Point | |eval p.2 (f p.1) - eval p.2 (f w)| < ε}
  have ho : IsOpen V := isOpen_lt
    (hc.sub (hc.comp (continuous_const (y := w) |>.prodMk continuous_snd))).abs
    continuous_const
  have hs : ({w} : Set E) ×ˢ cellBox ⊆ V := by
    rintro ⟨z,x⟩ ⟨hz,_⟩
    change z = w at hz
    change |eval x (f z) - eval x (f w)| < ε
    rw [hz,sub_self,abs_zero]
    exact hε
  obtain ⟨a,b,ha,_,hw,hb,he⟩ :=
    generalized_tube_lemma isCompact_singleton (show IsCompact cellBox from isCompact_Icc) ho hs
  filter_upwards [hy (ha.mem_nhds (hw (mem_singleton w)))] with S hS
  intro x
  obtain ⟨z,hz,hv⟩ := representative x
  rw [← hv,← hv]
  exact he (show (y S,z) ∈ a ×ˢ b from ⟨hS,hb hz⟩)

#print axioms smooth_limit
end ADM.Quantum.LatticeAtlas
