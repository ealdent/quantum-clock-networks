import LatticeChartSecant

/-! # Second derivatives as jets of first divided differences -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff
open Contact
open ShapeTime (joint)
open EinsteinKinetic (MatJet)
variable {F D : ℝ → R} {f : R}


theorem smooth_dt (h : ContDiff ℝ ∞ (joint F)) :
    ∃ G : ℝ → R, ContDiff ℝ ∞ (joint G) ∧
       ∀ t x, HasDerivAt (fun r => eval x (F r)) (eval x (G t)) t := by
  let d := fun p : ℝ × Point => fderiv ℝ (joint F) p (1,0)
  have hs : ContDiff ℝ ∞ d := (contDiff_infty_iff_fderiv.mp h).2.clm_apply contDiff_const
  have hd (t : ℝ) (x : Point) :
      HasDerivAt (fun r => eval x (F r)) (d (t,x)) t :=
    by
      change HasDerivAt (fun r => joint F (r,x)) (fderiv ℝ (joint F) (t,x) (1,0)) t
      exact ((h.differentiable (by simp)) (t,x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have hp (t : ℝ) (i : I) (x : Point) : d (t,x+(2*Real.pi) • axis i) = d (t,x) := by
    apply (hd t _).unique
    exact (hd t x).congr_of_eventuallyEq (Eventually.of_forall fun u => periodic (F u) i x)
  exact ⟨fun t => ⟨fun x => d (t,x),hs.comp (contDiff_const.prodMk contDiff_id),hp t⟩,hs,hd⟩

theorem smooth_commute (h : ContDiff ℝ ∞ (joint F))
    (hd : ∀ t x, HasDerivAt (fun r => eval x (F r)) (eval x (D t)) t) (t : ℝ)
    (is : List I) (x : Point) :
    HasDerivAt (fun r => eval x (partials is (F r))) (eval x (partials is (D t))) t := by
  have hj : JetVariation (fun r => F (r+t)) (D t) := by
    refine ShapeTime.smooth_jets
      (h.comp (f := fun y : ℝ × Point => (y.1+t,y.2)) (by fun_prop)) ?_
    intro y
    simpa only [Function.comp_def,zero_add,mul_one] using
      ((hd (0+t) y).comp (0:ℝ) ((hasDerivAt_id' 0).add_const t))
  have e := (hj is).pointwise x
  have ht := (hasDerivAt_id' t).sub_const t
  rw [← sub_self t] at e
  simpa only [Function.comp_def,sub_add_cancel,mul_one] using e.comp t (h := fun r : ℝ => r-t) ht

private def cutoff (δ t : ℝ) : ℝ := t * Real.smoothTransition (2 - 2*t^2/δ^2)

private theorem cutoff_smooth (δ : ℝ) : ContDiff ℝ ∞ (cutoff δ) := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiff_id.mul (h.comp (f := fun t : ℝ => 2 - 2*t^2/δ^2) (by fun_prop))

private theorem cutoff_lt {δ : ℝ} (hd : 0 < δ) (t : ℝ) : |cutoff δ t| < δ := by
  unfold cutoff
  rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  rcases lt_or_ge |t| δ with ht|ht
  · exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)) ht
  · have h : 2 - 2*t^2 / δ^2 ≤ 0 := by
      rw [sub_nonpos,le_div_iff₀ (sq_pos_of_pos hd)]
      nlinarith [sq_abs t,sq_le_sq' (by linarith : -|t| ≤ δ) ht]
    rw [Real.smoothTransition.zero_of_nonpos h,mul_zero]
    exact hd

private theorem cutoff_id (δ : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, cutoff δ t = t := by
  have h : Continuous (fun t : ℝ => 2 - 2*t^2/δ^2) := by fun_prop
  have e : 1 < (2 - 2*(0:ℝ)^2/δ^2) := by norm_num
  filter_upwards [(h.tendsto 0).eventually (lt_mem_nhds e)] with t ht
  rw [cutoff,Real.smoothTransition.one_of_one_le (le_of_lt ht),mul_one]


theorem second_jet (h : SmoothNear F) : ∃ a b : R,
    JetVariation F a ∧ JetVariation (secant F a) b := by
  obtain ⟨δ,hd,he⟩ := h
  let G := fun t => F (cutoff δ t)
  have hG : ContDiff ℝ ∞ (joint G) :=
    he.comp_contDiff (f := fun y : ℝ × Point => (cutoff δ y.1,y.2))
      (((cutoff_smooth δ).comp contDiff_fst).prodMk contDiff_snd) (fun _ => cutoff_lt hd _)
  have e : G =ᶠ[𝓝 0] F := (cutoff_id δ).mono (fun _ ht => congrArg F ht)
  obtain ⟨A,hA,hg⟩ := smooth_dt hG
  obtain ⟨B,_,ha⟩ := smooth_dt hA
  refine ⟨A 0,(1/2:ℝ) • B 0,(ShapeTime.smooth_jets hG (hg 0)).congr e,?_⟩
  refine (quotient_jet (smooth_commute hG hg) (ShapeTime.smooth_jets hA (ha 0))).congr ?_
  filter_upwards [e] with t ht
  rw [secant,secant,ht,e.self_of_nhds]

def slopeT (P : ℝ → Tensor R) (K : Tensor R) (t : ℝ) : Tensor R :=
  fun i j => secant (fun u => P u i j) (K i j) t

theorem matrix_jets {P : ℝ → Tensor R} (hp : ∀ i j, SmoothNear (fun t => P t i j)) :
    ∃ A B : Tensor R, MatJet P A ∧ MatJet (slopeT P A) B := by
  choose a b ha hb using fun i j => second_jet (hp i j)
  exact ⟨a,b,ha,hb⟩

#print axioms matrix_jets
end ADM.Quantum.LatticeChart
