import LatticeChartHarmonic

/-! # Uniform bounds for every derivative and joint smoothness -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter LocalHessian
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Term

theorem profile_jet (a : (Term E)) (k : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ k a.profile x‖ ≤ |a.c| := by
  have d : ContDiff ℝ k (fun t : ℝ => Real.sin (t + a.r)) :=
    (contDiff_id.add contDiff_const).sin
  unfold profile
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_const_mul d.contDiffAt,
    iteratedDeriv_comp_add_const,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_iteratedDeriv_sin_le_one _ _)

theorem jet (a : (Term E)) (k : ℕ) (y : (Joint E)) :
    ‖iteratedFDeriv ℝ k a.sample y‖ ≤ k.factorial * a.mass := by
  rw [sample_eq,a.wavevector.iteratedFDeriv_comp_right (i:=k)
    (a.profile_smooth.of_le (show (k:WithTop ℕ∞) ≤ ∞ from mod_cast le_top (a:=(k:ℕ∞)))) y le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have h : a.κ ^ k ≤ Real.exp a.κ * k.factorial :=
    (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp
      (Real.pow_div_factorial_le_exp a.κ a.κ_nonneg k)
  exact (mul_le_mul (a.profile_jet k _) ((pow_le_pow_left₀ (norm_nonneg _)
    a.wavevector_bound k).trans h) (by positivity) (abs_nonneg _)).trans_eq (by
      unfold mass κ
      ring)

end Term

variable {ι : Type} {f : (Family E)} {a : ι → (Term E)}

theorem smooth_sum (h : Summable fun i => (a i).mass) :
    ContDiff ℝ ∞ (fun y : Term.Joint E => ∑' i, (a i).sample y) :=
  contDiff_tsum (v := fun k i => k.factorial * (a i).mass)
    (fun i => (a i).sample_smooth) (fun _ _ => h.mul_left _) fun k i x _ => (a i).jet k x

theorem realize (a : ι → (Term E)) (h : Summable fun i => (a i).mass) : ∃ f, Series f a := by
  let u (s : E) : R := ⟨fun x => ∑' i, (a i).sample (s,x),
    (smooth_sum h).comp (contDiff_const.prodMk contDiff_id),fun j x => tsum_congr fun i =>
      periodic ((a i).value s) j x⟩
  exact ⟨u,fun s x => (h.of_norm_bounded (fun i => (a i).eval_le s x)).hasSum⟩

theorem Series.smooth (hf : Series f a) (h : Summable fun i => (a i).mass) :
    ContDiff ℝ ∞ (fun y : E × Point => eval y.2 (f y.1)) := by
  have e : (fun y : E × Point => eval y.2 (f y.1)) =
    (fun y => ∑' i, (a i).sample y) := funext fun y => (hf y.1 y.2).tsum_eq.symm
  rw [e]
  exact smooth_sum h

#print axioms Term.jet
#print axioms realize
#print axioms Series.smooth

end ADM.Quantum.LatticeChart
