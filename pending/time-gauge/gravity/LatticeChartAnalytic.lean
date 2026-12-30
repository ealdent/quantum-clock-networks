import LatticeChartPower

/-! # Interchanging the Fourier and Taylor sums on a true open ball -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff NNReal ENNReal
variable {ι : Type} {a : ι → Term E} {f : Family E} {r : ℝ}

theorem Series.analytic (ha : Series f a) (hs : Summable fun i => (a i).mass)
    (x : Term.Joint E) :
    AnalyticAt ℝ (fun y : Term.Joint E => TorusSpace.eval y.2 (f y.1)) x := by
  let p : FormalMultilinearSeries ℝ (Term.Joint E) ℝ := fun n => ∑' i, (a i).power x n
  have hp (n : ℕ) : HasSum (fun i => (a i).power x n) (p n) :=
    (hs.of_norm_bounded (fun i => (a i).power_bound x n)).hasSum
  refine ⟨p,1,?_,zero_lt_one,?_⟩
  · have e : ∀ n : ℕ, ‖p n‖ * ((1:ℝ≥0):ℝ)^n ≤ ∑' i, (a i).mass := by
      intro n
      rw [NNReal.coe_one,one_pow,mul_one]
      exact (hp n).norm_le_of_bounded hs.hasSum (fun i => (a i).power_bound x n)
    simpa only [ENNReal.coe_one] using p.le_radius_of_bound _ e
  intro y hy
  rw [EMetric.mem_ball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_one] at hy
  let F := fun (n : ℕ) (i : ι) => (a i).power x n (fun _ => y)
  have hF : Summable (Function.uncurry F) := by
    have H := (summable_geometric_of_lt_one (norm_nonneg y) hy).mul_of_nonneg hs
      (fun n => by positivity) (fun i => (a i).nonneg)
    apply H.of_norm_bounded
    rintro ⟨n,i⟩
    have e := ((a i).power x n).le_opNorm (fun _ => y)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at e
    exact e.trans ((mul_le_mul_of_nonneg_right ((a i).power_bound x n)
      (by positivity : 0 ≤ ‖y‖^n)).trans_eq (mul_comm _ _))
  have h₁ (n : ℕ) : (∑' i, F n i) = p n (fun _ => y) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Term.Joint E) ℝ
      (fun _ => y)).hasSum (hp n)).tsum_eq
  have h₂ (i : ι) : (∑' n, F n i) = (a i).sample (x+y) := ((a i).series x y).tsum_eq
  have e : HasSum (fun n => ∑' i, F n i) (eval (x+y).2 (f (x+y).1)) := by
    refine hF.prod.hasSum_iff.mpr ?_
    simp only [Function.uncurry_apply_pair]
    rw [← hF.tsum_comm]
    simp_rw [h₂]
    exact (ha _ _).tsum_eq
  simpa only [h₁] using e

theorem Cost.analytic (hf : Cost f r) :
    ContDiff ℝ ω (fun y : Term.Joint E => TorusSpace.eval y.2 (f y.1)) := by
  obtain ⟨ι,a,ha,hs,_⟩ := hf
  exact contDiff_iff_contDiffAt.mpr fun y => (ha.analytic hs y).contDiffAt

theorem Cost.analytic_mean (hf : Cost f r) :
    ContDiff ℝ ω (fun y => avg (f y)) := by
  have e := hf.mean.analytic.comp (contDiff_id.prodMk (contDiff_const (c := (0:Point))))
  simpa only [Function.comp_def,id_eq,map_smul,map_one,smul_eq_mul,mul_one] using e

variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S}

theorem Chart.analytic_at (hd : Inside s u.t d) : AnalyticAt ℝ u.H d :=
  (u.diff_of_mean u.traced.analytic_mean hd).analyticAt

theorem Chart.analytic :
    ∀ᶠ d in 𝓝 ((s,0,0) : Input S), AnalyticAt ℝ u.H d :=
  u.near.mono fun _ hd => u.analytic_at hd

#print axioms Series.analytic
#print axioms Chart.analytic
end ADM.Quantum.LatticeChart
