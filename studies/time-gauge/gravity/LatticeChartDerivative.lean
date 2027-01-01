import LatticeChartProfile

/-! # Termwise spatial differentiation of the realized constraint corrections -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter LocalHessian
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Term.d_le (a : (Term E)) (s : E) (x : Point) (j : I) :
    ‖eval x (chart.d j (a.value s))‖ ≤ a.mass := by
  rw [Term.value,Derivation.map_smul,LatticeTT.d_sine,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,cosine_eval,Real.norm_eq_abs,abs_mul,abs_mul,Term.mass]
  have le : |(a.p j:ℝ)| ≤ a.size :=
    Finset.single_le_sum (f:=fun i => |(a.p i:ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
  exact le.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)))

variable {ι : Type} {f : (Family E)} {a : ι → (Term E)}

theorem Series.d (hf : Series f a) (h : Summable fun i => (a i).mass)
    (s : E) (x : Point) (j : I) :
    HasSum (fun i => eval x (chart.d j ((a i).value s))) (eval x (chart.d j (f s))) := by
  have d := hasDerivAt_tsum h (fun i => hasDerivAt_axis j ((a i).value s) x)
    (fun i y => (a i).d_le s (x + y • axis j) j)
    (y₀ := 0) (hf s _).summable 0
  have e (y : ℝ) := (hf s (x + y • axis j)).tsum_eq
  simp_rw [e] at d
  have r := d.unique (hasDerivAt_axis j (f s) x 0)
  simp only [zero_smul,add_zero] at r
  rw [← r]
  exact (h.of_norm_bounded (fun i => (a i).d_le s x j)).hasSum

#print axioms Term.d_le
#print axioms Series.d

end ADM.Quantum.LatticeChart
