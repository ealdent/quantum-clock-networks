import LatticeReducedJets

/-! # Cubic kinetic coefficient on the exact TT complement -/
noncomputable section
namespace ADM.Quantum.LatticeReduced
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeExact
open LatticeCharge (Site Data charge synth)
open EinsteinKinetic (MatJet)
open LatticeTT (TT)

def kineticCubic (h k : Tensor R) :=
  avg (pair k (act h k + act k h))

def kineticFactor (h : Tensor R) (K : Mat) (t : ℝ) :=
  avg (inv h t * kin (g (path h t)).q (K t) (K t))

variable {h k b : Tensor R} {K : Mat}

theorem kinetic_start (h : Tensor R) (h0 : K 0 = k) (hk : pair delta k = 0) :
    kineticFactor h K 0 = avg (pair k k) := by
  rw [kineticFactor,inv_base,one_mul,path_start,flat_q,h0,kin,delta_both,hk,
    zero_mul,mul_zero,sub_zero]

theorem kinetic_differential (hh : Transverse h) (h0 : K 0 = k) (hk : pair delta k = 0)
    (hK : MatJet K b) :
    HasDerivAt (kineticFactor h K) (kineticCubic h k + 2*avg (pair k b)) 0 := by
  let A := fun t => (g (path h t)).q
  have ha : MatJet A h := metric_jet hh
  have e : A 0 = delta := by unfold A; rw [path_start,flat_q]
  have hb : MatJet (fun t => both (A t) (K t)) (act h k + (b + act k h)) := by
    have v (t : ℝ) : both (A t) (K t) = act (A t) (act (K t) (A t)) := by
      rw [both_act,sym_transpose (g _).sq]
    simpa only [v,e,h0,delta_act,act_delta] using ha.mul (hK.mul ha)
  have h₁ := pair_jet hK hb
  have h₂ := pair_jet ha hK
  have h₃ := (w_jet hh).mul (h₁.sub ((JetVariation.const (half R)).mul (h₂.mul h₂)))
  simp only [inv_base,zero_mul,zero_add,one_mul,e,h0,delta_both,hk,mul_zero,add_zero,
    sub_zero] at h₃
  have d : HasDerivAt (kineticFactor h K)
      (avg (pair b k + pair k (act h k + (b + act k h)))) 0 := h₃.base.average
  rw [kineticCubic]
  simp only [pair_add,map_add,pair_comm b k] at d ⊢
  convert d using 1
  ring

/-- Orthogonality removes the only dependence of the cubic kinetic
coefficient on the nonlinear lift. -/
theorem kinetic_derivative (hh : Transverse h) {δ r : ℝ} (hd : 0 < δ)
    {Z : Mat} (hr : Regular Z r) (s : ℝ) (S : Finset Site) (p : Data) :
    HasDerivAt (kineticFactor h (normalized δ (dual s (metricField S p)) Z))
      (kineticCubic h (dual s (metricField S p))) 0 := by
  have ht : pair delta (dual s (metricField S p)) = 0 := by
    rw [dual,pair_rate,(metric_tt S p).trace,smul_zero]
  have e : avg (pair (dual s (metricField S p)) (Z 0)) = 0 := by
    rw [dual,rate_pair,map_smul,pair_comm,(hr.normal 0).metric,smul_zero]
  simpa only [e,mul_zero,add_zero] using
    kinetic_differential hh (normalized_zero _ _ _) ht (normalized_jet hd _ hr.cost)

theorem kinetic_factor (h : Tensor R) (δ : ℝ) (k : Tensor R) (Z : Mat) (t : ℝ) :
    avg (inv h t * kin (g (path h t)).q (lifted δ k Z t) (lifted δ k Z t)) =
      t^2 * kineticFactor h (normalized δ k Z) t := by
  rw [lifted_factor,kin_scale_left,kin_scale_right,smul_smul,← sq,mul_smul_comm,
    map_smul,smul_eq_mul,kineticFactor]

#print axioms kinetic_differential
#print axioms kinetic_derivative
end ADM.Quantum.LatticeReduced
