import LatticeShearNormal

/-! # Homogeneous trace-free shear is missing from every chart momentum -/
noncomputable section
namespace ADM.Quantum.LatticeShear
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
open LatticeChart
open EinsteinKinetic (MatJet)
variable {S : Finset Site} {c : ℝ} (u : LatticeChart.Chart S 0 c)


structure Probe (θ : Tensor R) : Prop where
  sym : Sym θ
  trace : pair delta θ = 0
  fixed : ∀ i j, θ i j = eval 0 (θ i j) • (1:R)

variable {θ P : Tensor R}

theorem Probe.constant (h : Probe θ) (i j k : I) : chart.d k (θ i j) = 0 := by
  rw [h.fixed,Derivation.map_smul,Derivation.map_one_eq_zero,smul_zero]

theorem Probe.tt (h : Probe θ) : Transverse θ := by
  refine ⟨h.sym,h.trace,?_,fun i j => ?_⟩
  · funext j
    simp [divT,h.constant]
  rw [h.fixed]
  exact Trig.one.scale _

theorem mean_field (p : Coord S) (i j : I) : avg (field p i j) = 0 := by
  change avg (synth S (extend p) (some (i,j))) = 0
  have e (a : Site) (b : Fin 2) :
      avg (TensorForm.vector (idx a b) (some (i,j))) = 0 := by
    change avg (LatticeTT.pol a.1.val a.2 i j • sine a.1.val (TensorForm.shift b)) = 0
    rw [map_smul,mean_sine (TensorForm.forward_ne a.1.property),smul_zero]
  simp only [synth,LatticeCharge.sectionField,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,
    map_sum,map_add,map_smul,e,smul_zero,zero_add,Finset.sum_const_zero]

theorem Probe.field_zero (h : Probe θ) (p : Coord S) : avg (pair θ (field p)) = 0 := by
  have e (i j : I) : avg (θ i j * field p i j) = 0 := by
    rw [h.fixed,smul_mul_assoc,one_mul,map_smul,mean_field,smul_zero]
  simp only [pair,map_sum,e,Finset.sum_const_zero]

theorem chart_momentum (h : Probe θ) (d : Input S) : avg (pair θ (u.P d)) = 0 := by
  rw [LatticeChart.Chart.P,pair_add,pair_rate,map_add,map_smul,h.field_zero,
    (u.complement d).cut θ h.sym h.trace h.tt.div,smul_zero,add_zero]

theorem chart_deriv (h : Probe θ) (d : ℝ → Input S) (r : ℝ) :
    HasDerivAt (fun t => avg (pair θ (u.P (d t)))) 0 r := by
  simp only [chart_momentum u h]
  exact hasDerivAt_const r 0

theorem Probe.flux_zero (h : Probe θ) (hp : Sym P) (hd : divT chart P = 0) :
    flux θ P = 0 := by
  have hu (i : I) : (∑ k, chart.d k (P k i)) = 0 := congrFun hd i
  funext a
  simp only [flux,h.constant,mul_zero,zero_sub,Derivation.leibniz,smul_eq_mul,
    zero_add,Finset.sum_neg_distrib,Finset.sum_add_distrib]
  have e₁ : (∑ i, ∑ j, θ a j * chart.d i (P i j)) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hu,mul_zero,Finset.sum_const_zero]
  have e₂ : (∑ i, ∑ j, θ i a * chart.d j (P i j)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp_rw [hp i]
    rw [← Finset.mul_sum,hu,mul_zero]
  rw [e₁,e₂,zero_add,neg_zero,Pi.zero_apply]

#print axioms Probe.flux_zero
#print axioms chart_deriv
end ADM.Quantum.LatticeShear
