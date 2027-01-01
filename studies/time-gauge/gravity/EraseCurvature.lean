import NormalTraceTilt
import ConformalCurvature

/-! # Erasing the metric in the conformal curvature variation
The trace direction is one half of the momentum Hessian applied to tr(q).
The off-diagonal contractions cancel in the sum, with no diagonal ansatz.
-/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

theorem read_metricTrace (z : Q) :
    region.read z metricTrace = pair (g z).q delta := by
  rw [pair_comm,pair_delta]
  simp only [metricTrace,diag,map_sum,read_q]

theorem trace_halfDensity (z : Q) :
    region.velocity z halfDensity (step metricTrace z) =
      (-1/8:ℝ) • (region.read z (metricTrace * metric.w) * region.read z halfDensity) := by
  rw [velocity_halfDensity,trace_v,halfWeight,← Half.factor_eq,Half.factor,
    map_mul (region.read z),map_mul (region.read z),read_metricTrace,read_w]
  apply eval_ext
  intro x
  simp only [map_mul,map_pow,map_neg,map_smul,smul_eq_mul]
  rw [show eval x (half R) = 1/2 from rfl]
  ring

theorem trace_dens (z : Q) (i j : I) :
    region.velocity z (metric.dens i j) (step metricTrace z) =
      -delta i j + (1/4:ℝ) •
        (region.read z (metricTrace * metric.w) * region.read z (metric.dens i j)) := by
  change region.velocity z (metric.v * metric.b i j) _ =
    -delta i j + (1/4:ℝ) •
      (region.read z (metricTrace * metric.w) * region.read z (metric.v * metric.b i j))
  rw [Region.velocity_mul,trace_v,trace_b,map_mul (region.read z),map_mul (region.read z),
    read_v,read_b,read_metricTrace,read_w]
  apply eval_ext
  intro x
  have e := congrArg (eval x) (g z).volume
  rw [map_mul,map_one] at e
  simp only [map_mul,map_pow,map_sub,map_add,map_neg,map_smul,smul_eq_mul]
  rw [show eval x (half R) = 1/2 from rfl]
  linear_combination (eval x (pair (g z).q delta) * eval x ((g z).b i j) / 4 -
    eval x (delta i j)) * e

private def entry (a b : L) (i j : I) : L :=
  metric.dens i j * region.space.d j a * region.space.d i b

private theorem sum_entry (a b : L) :
    region.space.dir (Conformal.flux a) b = ∑ i, ∑ j, entry a b i j := by
  simp only [Electric.Chart.dir,Conformal.flux,applyVec,grad,Finset.sum_mul,entry]

private theorem dvolume (z : Q) (i : I) :
    chart.d i (region.read z metric.v) =
      2 * region.read z halfDensity * chart.d i (region.read z halfDensity) := by
  rw [← Half.half_sq,pow_two,map_mul (region.read z),Derivation.leibniz,
    smul_eq_mul]
  ring

private theorem trace_entry (z : Q) (i j : I) :
    region.velocity z (entry halfDensity halfDensity i j) (step metricTrace z) =
      -(delta i j * chart.d j (region.read z halfDensity) * chart.d i (region.read z halfDensity))
      - (1/16:ℝ) •
          (region.read z (entry metric.v (metricTrace * metric.w) i j)
          +region.read z (entry metric.v (metricTrace * metric.w) j i)) := by
  have symm : metric.dens j i = metric.dens i j := by
    change metric.v * metric.b j i = metric.v * metric.b i j
    rw [metric.sb]
  simp only [entry,Region.velocity_mul,trace_dens,Region.velocity_space,trace_halfDensity,
    Derivation.map_smul,map_mul (region.read z),Region.read_space,symm,read_v]
  simp only [Derivation.leibniz,smul_eq_mul]
  have d := dvolume z
  simp only [read_v] at d
  simp only [d]
  apply eval_ext
  intro x
  simp only [map_mul,map_sub,map_add,map_neg,map_smul,map_ofNat,smul_eq_mul]
  ring


private theorem trace_sum (a : I → R) (b : I → I → R) :
    (∑ i, ∑ j, (-(delta i j * a j * a i) - (1/16:ℝ) • (b i j + b j i))) =
      -(∑ i, a i * a i) - (1/8:ℝ) • (∑ i, ∑ j, b i j) := by
  have d : ∀ i, ∑ j, delta i j * a j * a i = a i * a i := by
    intro i
    simp [delta]
  simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib,← Finset.smul_sum,
    Finset.sum_add_distrib,d]
  rw [Finset.sum_comm (f:=fun i j => b j i)]
  rw [smul_add,← add_smul,show (1/16:ℝ) + 1/16 = 1/8 by norm_num]

theorem trace_gradient (z : Q) :
    region.velocity z (region.space.dir (Conformal.flux halfDensity) halfDensity)
        (step metricTrace z) =
      -region.read z (gradientTest halfDensity) - (1/8:ℝ) •
        region.read z (region.space.dir (Conformal.flux metric.v) (metricTrace * metric.w)) := by
  rw [sum_entry,sum_entry]
  simp only [velocity_sum,trace_entry,gradientTest,map_sum]
  rw [trace_sum (fun i => chart.d i (region.read z halfDensity))
    (fun i j => region.read z (entry metric.v (metricTrace * metric.w) i j))]
  simp only [map_mul (region.read z),Region.read_space]

theorem trace_gradient_value (z : Q) :
    region.calculus.value z (Γ metricTrace (region.space.dir (Conformal.flux halfDensity)
      halfDensity)) =
    -region.calculus.value z (gradientTest halfDensity) - (1/8:ℝ) *
      region.calculus.value z (region.space.dir (Conformal.flux metric.v)
        (metricTrace * metric.w)) := by
  rw [gamma_step,trace_gradient,map_sub,map_neg,map_smul,smul_eq_mul]
  rfl

#print axioms read_metricTrace
#print axioms trace_halfDensity
#print axioms trace_dens
#print axioms trace_gradient
#print axioms trace_gradient_value
end ADM.Quantum.NormalField
