import GravConditionalTangent

/-! # Conditional states belong to the actual closed metric-rate domain -/

noncomputable section
namespace ADM.Quantum.GravJoint.Conditional
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_dense poly_mem norm_weighted)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

theorem theta_graph (k : ℝ) : Rate.thetaGraph (state k) (thetaState k) := by
  filter_upwards [twist_ae k (tensor (WJ 1) (WJ X)),tensor_ae (WJ 1) (WJ X),
    WJ_ae 1,state_ae k] with t a b c d
  rw [thetaState,a,b,c,eval_one,one_smul,d]
  filter_upwards [rotate_ae (k*clock t) (WJ X),WJ_ae X,ray_ae (k*clock t)] with z e f g
  rw [e,f,g,eval_X,mul_comm]

theorem variance_graph (k : ℝ) : Rate.varianceGraph (state k) (varianceState k) := by
  filter_upwards [twist_ae k (tensor (WJ X) (WJ 1)),tensor_ae (WJ X) (WJ 1),
    WJ_ae X,state_ae k] with t a b c d
  rw [varianceState,a,b,c,eval_X,map_smul,d,ray]

def momentumState (k : ℝ) : Space :=
  (-(k:ℂ)) • thetaState k + (-Complex.I * (3/4:ℂ)) • (state k - varianceState k)

theorem momentum_graph (u : Interaction) (r : Stationary.Critical u) (k : ℝ) :
    (state k,momentumState k) ∈ Rate.graph u r := by
  have h₁ : Complex.I * (-(k:ℂ)) = -Complex.I * k := by ring
  have h₂ : Complex.I * (-Complex.I * (3/4:ℂ)) = 3/4 := by
    rw [← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
  rw [Rate.generator_iff,momentumState,smul_add,smul_smul,smul_smul,h₁,h₂]
  exact joint_derivative k

/-- The correction from the finite clock envelope is part of the identity. -/
theorem balance (k : ℝ) :
    momentumState k + (k:ℂ) • thetaState k +
      (Complex.I * (3/4:ℂ)) • (state k - varianceState k) = 0 := by
  rw [momentumState,neg_mul,neg_smul,neg_smul]
  abel

/-- Simultaneous approximation of the state and its metric rate by actual
constrained-test representatives. -/
theorem test_approximation (u : Interaction) (r : Stationary.Critical u) (k : ℝ) :
    ∃ p : ℕ → GravStationary.Test u,
      Tendsto (fun n => packet u r (p n)) atTop (𝓝 (state k)) ∧
      Tendsto (fun n => packet u r (GravStationary.conjugate u r (p n)))
        atTop (𝓝 (momentumState k)) := by
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp
    (show (state k,momentumState k) ∈ closure (Rate.core u r : Set (Space × Space))
       from momentum_graph u r k)
  have hd (n) : ∃ p : GravStationary.Test u,
      (packet u r p,packet u r (GravStationary.conjugate u r p)) = g n := hg n
  choose p hp using hd
  rw [← funext hp] at ht
  exact ⟨p,ht.fst_nhds,ht.snd_nhds⟩

#print axioms theta_graph
#print axioms variance_graph
#print axioms momentum_graph
#print axioms balance
#print axioms test_approximation
end ADM.Quantum.GravJoint.Conditional
