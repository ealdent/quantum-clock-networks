import TorusMotionBase
import TorusStaticKinCoercive

/-! # Frozen scalar correction of the kinetic form on a homogeneous torus

The test tensor need not satisfy the momentum constraint. We retain exactly
one divergence term, also for states of nonzero translation charge. -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open TorusSpace Wheeler
open LatticeLift (kin kin_scale_left kin_scale_right kin_add_left kin_add_right
  div_add div_scale pair_rate rate_pair)
open TorusStaticKin (lap hess correction reduce inverse_constant correction_div correction_null
  correction_sym correction_trace correction_pair kin_swap reduce_trace)
open TorusLapse (Cap)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {z : Q} {B A : Tensor R} {f : R}


/-- Symmetric correction defined by the constant inverse metric. -/
def gaugePart (z : Q) (f : R) : Tensor R := (1/2:ℝ) • correction (g z).b f

theorem gauge_split (z : Q) (B : Tensor R) (f : R) :
    reduce (g z).b B f + gaugePart z f = B := by
  rw [reduce,gaugePart,add_assoc,← add_smul]
  norm_num

theorem gauge_div (hq : ∀ i j k, chart.d k ((g z).q i j) = 0) (f : R) :
    divT chart (gaugePart z f) = 0 := by
  rw [gaugePart,LatticeLift.div_scale,correction_div (g z).sb (inverse_constant z hq),smul_zero]

theorem gauge_trace (z : Q) (f : R) :
    pair (g z).q (gaugePart z f) = lap (g z).b f := by
  rw [gaugePart,pair_rate,correction_trace]
  apply eval_ext
  intro x
  simp only [map_smul,map_mul,map_ofNat,smul_eq_mul]
  ring

theorem gauge_hess_parts (B : Tensor R) (f : R) :
    avg (pair B (hess f)) = -avg (dot (divT chart B) (grad chart f)) := by
  simp only [pair,hess,jac,map_sum,LatticeGauge.parts]
  rw [Finset.sum_comm]
  simp only [dot,divT,grad,Finset.sum_mul,map_sum,Finset.sum_neg_distrib]

theorem gauge_kin_pair (z : Q) (B : Tensor R) (f : R) :
    avg (kin (g z).q B (gaugePart z f)) =
      (1/2:ℝ) * avg (dot (divT chart B) (grad chart f)) := by
  rw [gaugePart,kin_scale_right,correction_pair,map_smul,smul_eq_mul,
    map_neg,gauge_hess_parts,neg_neg]

theorem gauge_kin_zero (hq : ∀ i j k, chart.d k ((g z).q i j) = 0) (f : R) :
    avg (kin (g z).q (gaugePart z f) (gaugePart z f)) = 0 := by
  rw [gauge_kin_pair,gauge_div hq]
  simp [dot]

/-- The moving comparison retains the entire divergence error, with its sign. -/
theorem gauge_kin (hq : ∀ i j k, chart.d k ((g z).q i j) = 0) (B : Tensor R) (f : R) :
    avg (kin (g z).q B B) =
      avg (kin (g z).q (reduce (g z).b B f) (reduce (g z).b B f)) +
      avg (dot (divT chart B) (grad chart f)) := by
  have hc := correction_div (g z).sb (inverse_constant z hq) f
  simp only [reduce,kin_add_left,kin_add_right,kin_scale_left,kin_scale_right,
    kin_swap z (correction (g z).b f) B,map_add,map_smul,correction_null z hc,smul_eq_mul]
  rw [correction_pair,map_neg,gauge_hess_parts]
  ring

/-- Algebraic transpose of the trace-adjusted Hessian. -/
def gaugeAdj (J F : Tensor R) : Tensor R := pair F J • J - both J F

theorem gaugeAdj_pair (z : Q) (F : Tensor R) (f : R) :
    pair F (correction (g z).b f) = pair (gaugeAdj (g z).b F) (hess f) := by
  rw [correction,gaugeAdj,pair_sub,pair_mul,sub_pair,scale_pair,lap,
    pair_both _ F (hess f) (g z).sb,pair_comm (hess f),mul_comm]

theorem gauge_test_eq (z : Q) (F : Tensor R) (f : R) :
    avg (pair F (gaugePart z f)) =
      -(1/2:ℝ) * avg (dot (divT chart (gaugeAdj (g z).b F)) (grad chart f)) := by
  rw [gaugePart,pair_rate,map_smul,smul_eq_mul,gaugeAdj_pair,gauge_hess_parts]
  ring

theorem gauge_mean (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    (hA : ∀ i j k, chart.d k (A i j) = 0) (f : R) :
    avg (pair A (gaugePart z f)) = 0 := by
  have hJ := inverse_constant z hq
  have h : divT chart (gaugeAdj (g z).b A) = 0 := by
    funext j
    simp only [divT,gaugeAdj,pair,both,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      map_sub,map_sum,Derivation.leibniz,hA,hJ,mul_zero,Finset.sum_const_zero,
      add_zero,sub_zero,Pi.zero_apply]
  rw [gauge_test_eq,h]
  simp [dot]

theorem gauge_lap_mean (hq : ∀ i j k, chart.d k ((g z).q i j) = 0) (f : R) :
    avg (lap (g z).b f) = 0 := by
  rw [← gauge_trace,gauge_mean hq hq]

/-- Fixed correction, variable homogeneous metric. The frozen kinetic energy
has a minimum here even when the variation is not an isotropic dilation. -/
theorem gauge_min {q : ℝ → Q} {t : ℝ}
    (hq : ∀ᶠ r in 𝓝 t, ∀ i j k, chart.d k ((g (q r)).q i j) = 0) (f : R) :
    IsLocalMin (fun r => avg (kin (g (q r)).q (gaugePart (q t) f) (gaugePart (q t) f))) t := by
  have ht := hq.self_of_nhds
  have hs : Sym (gaugePart (q t) f) := LatticeLift.sym_scale (correction_sym (g (q t)).sb f) _
  filter_upwards [hq] with r hr
  change avg (kin (g (q t)).q (gaugePart (q t) f) (gaugePart (q t) f)) ≤ _
  rw [gauge_kin_zero ht]
  exact TorusStaticKin.kinetic_nonneg (q r) hr _ hs (gauge_div ht f) (gauge_mean ht hr f)

theorem gauge_null_derivative {q : ℝ → Q} {t d : ℝ}
    (hq : ∀ᶠ r in 𝓝 t, ∀ i j k, chart.d k ((g (q r)).q i j) = 0) (f : R)
    (hd : HasDerivAt (fun r => avg (kin (g (q r)).q
      (gaugePart (q t) f) (gaugePart (q t) f))) d t) : d = 0 :=
  (gauge_min hq f).hasDerivAt_eq_zero hd

/-- Choose a smooth mean-zero corrector by finite Fourier approximation. -/
theorem gauge_choose (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    (B : Tensor R) {η : ℝ} (hη : 0 < η) :
    ∃ f : R, avg f = 0 ∧
      L (pair (g z).q (reduce (g z).b B f) - avg (pair (g z).q B) • (1 : R)) ≤ η ∧
      L (pair (g z).q (reduce (g z).b B f)) ≤ |avg (pair (g z).q B)| + η := by
  let t := pair (g z).q B
  obtain ⟨a,_,ha⟩ := TorusStaticKin.approximate z hq t (sq_pos_of_pos hη)
  let f := LatticeExact.center a
  have hf : avg f = 0 := by
    simp only [f,LatticeExact.center,map_sub,map_smul,avg_one,smul_eq_mul,mul_one,sub_self]
  have e : lap (g z).b f = lap (g z).b a := by
    simp [f,LatticeExact.center,lap,hess,jac,grad,pair,Derivation.map_smul]
  have hm : avg (t - lap (g z).b a) = avg t := by rw [map_sub,gauge_lap_mean hq,sub_zero]
  have hs : ∀ b : R, avg ((LatticeExact.center b)^2) = avg (b^2) - (avg b)^2 := by
    intro b
    have he := TorusStaticKin.residual_identity (0:R) b
    have sn (x : R) : (-x)^2 = x^2 := by ring
    rw [zero_sub,zero_sub,sn,sn,map_neg,map_zero] at he
    linarith only [he]
  refine ⟨f,hf,?_,?_⟩
  · rw [reduce_trace,e,L,← pow_two]
    apply Real.sqrt_le_iff.mpr
    refine ⟨hη.le,?_⟩
    change avg ((t - lap (g z).b a - avg t • (1:R))^2) ≤ η^2
    rw [← hm]
    change avg ((LatticeExact.center (t - lap (g z).b a))^2) ≤ _
    rw [hs,hm]
    linarith only [ha]
  · rw [reduce_trace,e,L,← pow_two]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    change avg ((t - lap (g z).b a)^2) ≤ (|avg t| + η)^2
    nlinarith only [ha,sq_abs (avg t),mul_nonneg (abs_nonneg (avg t)) hη.le]

#print axioms gauge_kin
#print axioms gauge_mean
#print axioms gauge_null_derivative
#print axioms gauge_choose
end ADM.Quantum.Motion
