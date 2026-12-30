import TorusStaticKinCoercive

/-! # Sharpness of the mean trace bound and the role of pointwise trace -/
noncomputable section
namespace ADM.Quantum.TorusStaticKin
open TorusSpace Wheeler
open LatticeLift (kin mean_sine)
open LatticeTT (Lattice)
open LocalHessian (sine sine_eval phase)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 850000

/-- The inverse metric attains the negative lower bound when the mean is retained. -/
theorem pure_trace (z : Q) (hq : ∀ i j k, chart.d k ((g z).q i j) = 0) :
    Sym (g z).b ∧ divT chart (g z).b = 0 ∧ avg (pair (g z).q (g z).b) = 3 ∧
      avg (kin (g z).q (g z).b (g z).b) = -3/2 := by
  refine ⟨(g z).sb,?_,?_,?_⟩
  · funext j
    simp only [divT,inverse_constant z hq,Finset.sum_const_zero,Pi.zero_apply]
  · have he : pair (g z).q (g z).b = (3:ℝ) • (1:R) := by
      rw [(g z).trace_dim]
      apply eval_ext
      intro x
      rw [map_ofNat,map_smul,map_one,smul_eq_mul,mul_one]
    rw [he,map_smul,avg_one,smul_eq_mul,mul_one]
  · have he : kin (g z).q (g z).b (g z).b = (-3/2:ℝ) • (1:R) := by
      rw [kin,(g z).lower_inverse,pair_comm (g z).b (g z).q,(g z).trace_dim]
      apply eval_ext
      intro x
      simp only [map_sub,map_mul,map_ofNat,map_smul,smul_eq_mul,map_one,
        show eval x (half R) = 1/2 from rfl]
      norm_num
    rw [he,map_smul,avg_one,smul_eq_mul,mul_one]

/-- Each nonzero lattice direction provides a nonzero zero-energy tensor
with vanishing mean trace, even at anisotropic constant metrics. -/
theorem null_wave (z : Q) (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    {p : Lattice} (hp : p ≠ 0) :
    let D := correction (g z).b (sine p (Real.pi/2))
    D ≠ 0 ∧ Sym D ∧ divT chart D = 0 ∧ avg (pair (g z).q D) = 0 ∧
      avg (kin (g z).q D D) = 0 := by
  dsimp only
  have hc := inverse_constant z hq
  have hd := correction_div (g z).sb hc (sine p (Real.pi/2))
  refine ⟨?_,correction_sym (g z).sb _,hd,?_,?_⟩
  · intro e
    have h := correction_trace z (sine p (Real.pi/2))
    rw [e,pair_zero,lap_wave hc] at h
    have a := congrArg (eval 0) h
    simp [sine_eval,phase,map_ofNat] at a
    linarith only [symbol_pos z hp,a]
  · rw [correction_trace,lap_wave hc,two_mul,map_add,map_smul,mean_sine hp,smul_zero,zero_add]
  · exact correction_null z hd (sine p (Real.pi/2))

/-- Pointwise trace removal gives strict positivity at every metric in Q. -/
theorem trace_free_pos (z : Q) (B : Tensor R) (ht : pair (g z).q B = 0) (hn : B ≠ 0) :
    0 < avg (kin (g z).q B B) := by
  obtain ⟨x,hx⟩ : ∃ x, atPoint B x ≠ 0 := by
    by_contra! h
    apply hn
    funext i j
    apply eval_ext
    intro x
    rw [Pi.zero_apply,Pi.zero_apply,map_zero]
    exact congrFun (congrFun (congrArg Matrix.of.symm (h x)) i) j
  rw [kin,ht,zero_mul,mul_zero,sub_zero]
  exact avg_pos_of_point _ (Chern.metric_norm_nonneg z B) x (Chern.metric_norm_pos z B x hx)

#print axioms pure_trace
#print axioms null_wave
#print axioms trace_free_pos
end ADM.Quantum.TorusStaticKin
