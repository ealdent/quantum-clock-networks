import SplitADMShift
import SplitADMNormal

/-!
The off-shell ADM identities at admissible metrics. The lapse has weight
minus five, and the shift in the normal bracket is a field-dependent
polynomial. The shift acts on the full density, including the volume power.
-/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Quantum

theorem wedge_weight (G : Metric chart) (f m : R) :
    Metric.wedge chart (weighted G f) (weighted G m) =
      G.v ^ 10 • Metric.wedge chart f m := by
  funext i
  simp only [Metric.wedge, weighted, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, grad,
    Derivation.leibniz]
  ring

theorem beta_metric (G : Metric chart) (hv : G.v * G.v = det G.q) (f m : R) :
    G.metricShift (weighted G f) (weighted G m) = beta chart G.q f m := by
  rw [Metric.metricShift, wedge_weight, apply_mul, beta, cof_metric, scale_apply,
    ← mul_smul, ← hv]
  congr 1
  ring

theorem normal_normal_at (z : Q) (x : Data) (hx : metric x = (g z).q) (f m : R) :
    pb (normal f) (normal m) x = gen (betaShift f m) x := by
  rw [normal_canonical z x hx, Metric.einstein _ _ _ _ _ _ rfl (one_mul _),
    beta_metric _ (g_square z), gen, val_betaShift, hx, Metric.D]
  change avg (pair (momentum x) (lie chart _ (g z).q) + 0 * _) = _
  rw [zero_mul,add_zero]

private theorem dir_zero (X : Vec R) : chart.dir X 0 = 0 := by
  simp [Electric.Chart.dir]

private theorem dir_fifth (X : Vec R) (v : R) :
    chart.dir X (v^5) = 5 * v^4 * chart.dir X v := by
  rw [show v^5 = v*v*v*v*v by ring]
  simp only [Electric.Chart.dir_mul]
  ring

private theorem vac_rate (G : Metric chart) (x : Data) (X : Vec R) :
    (G.energyJet (state x) (minimal 0) (G.shiftT X) (momentumRate chart X (momentum x)) 0 0).2 =
      densityRate chart X (G.energy (state x) (minimal 0)) := by
  have h : LocalPotential chart (state x) := by
    intro i
    change chart.d i 0 = 0 * chart.d i 0
    rw [map_zero, zero_mul]
  have hφ : chart.dir X (state x).φ = 0 := dir_zero X
  have hρ : densityRate chart X (state x).ρ = 0 := by
    change chart.dir X 0 + chart.div X * 0 = 0
    rw [dir_zero,mul_zero,add_zero]
  have e := G.energy_rate (state x) (minimal 0) X h
  rw [hφ,hρ] at e
  exact e

theorem weighted_rate (G : Metric chart) (hv : G.v * G.v = det G.q)
    (x : Data) (X : Vec R) (f : R) :
    f * rate G (momentum x) (momentum_sym x) (G.shiftT X) (momentumRate chart X (momentum x)) =
      densityRate chart X (f * density chart G.q (momentum x)) -
        lapseRate X f * density chart G.q (momentum x) := by
  rw [rate, density_metric G hv (momentum x) (momentum_sym x), Metric.vol_rate]
  rw [show vac (momentum x) (momentum_sym x) = state x from rfl, vac_rate]
  simp only [lapseRate, densityRate, Electric.Chart.dir_mul, dir_fifth]
  ring

theorem shift_normal_at (z : Q) (x : Data) (hx : metric x = (g z).q)
    (X : Vec R) (f : R) :
    pb (shift X) (normal f) x = gen (normal (lapseRate X f)) x := by
  have h := normal_change z x hx f ((g z).shiftT_sym X) (momentumRate chart X (momentum x))
  rw [Metric.lower_shift, project_eq (rate_sym X (momentum_sym x)),
    weighted_rate _ (g_square z), map_sub] at h
  have he : avg (densityRate chart X (f * density chart (g z).q (momentum x))) = 0 :=
    each_density chart X Torus.cell _
  rw [pb_swap, along_shift, hx, h, he, zero_sub, neg_neg, gen, val_normal, hx]

#print axioms wedge_weight
#print axioms beta_metric
#print axioms normal_normal_at
#print axioms weighted_rate
#print axioms shift_normal_at

end ADM.SplitADM
