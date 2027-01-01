import EinsteinKineticAction

/-! Restoring a positive length scale on the actual ADM configurations.
No spectral or large-volume assumption enters these identities. -/
noncomputable section
namespace ADM.Quantum.EinsteinKinetic
open EinsteinVertex TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

open HJ (rescale)

def size (s : ℝ) := T (Real.exp s)

theorem size_mul (s u : ℝ) : size s * size u = size (s+u) := by
  rw [size,size,size,T,T,T,← map_mul,Real.exp_add]

theorem size_cancel (s : ℝ) : size (-s) * size s = 1 := by
  rw [size_mul,neg_add_cancel,size,Real.exp_zero,T_one]

theorem scaled_q (s : ℝ) (z : Q) :
    (g (rescale (2*s) z)).q = size (2*s) • (g z).q := T_scale _ _

theorem scaled_b (s : ℝ) (z : Q) :
    (g (rescale (2*s) z)).b = size (-(2*s)) • (g z).b := by
  have e : act (g (rescale (2*s) z)).q (size (-(2*s)) • (g z).b) = delta := by
    rw [scaled_q,act_scale,scale_act,(g z).reverse,← mul_smul,size_cancel,one_smul]
  calc
    _ = act (g (rescale (2*s) z)).b delta := (act_delta _).symm
    _ = _ := by rw [← e,← act_assoc,(g _).inverse,delta_act]

theorem scaled_v (s : ℝ) (z : Q) :
    (g (rescale (2*s) z)).v = size (3*s) * (g z).v := by
  have e : det (size (2*s) • (g z).q) = size (2*s)^3 * det (g z).q := by
    simp only [det,Pi.smul_apply,smul_eq_mul]
    ring
  have a : size (2*s)^3 = size (3*s)^2 := by
    rw [pow_succ,pow_two,pow_two,size_mul,size_mul,size_mul]
    congr 1
    ring
  have q : (g (rescale (2*s) z)).v^2 = (size (3*s) * (g z).v)^2 := by
    rw [pow_two,g_square,scaled_q,e,a,mul_pow,pow_two (g z).v,g_square]
  apply eval_ext
  intro x
  have r := congrArg (eval x) q
  rw [map_pow,map_pow] at r
  refine (sq_eq_sq₀ (g_positive _ x).le ?_).mp r
  rw [map_mul,show eval x (size (3*s)) = Real.exp (3*s) from (eval x).commutes _]
  exact (mul_pos (Real.exp_pos _) (g_positive _ _)).le

theorem scaled_connection (s : ℝ) (z : Q) :
    (g (rescale (2*s) z)).G = (g z).G := by
  change raised (g (rescale (2*s) z)).b (first (half R) (gradient (g (rescale (2*s) z)).q)) =
    raised (g z).b (first (half R) (gradient (g z).q))
  have e : (g (rescale (2*s) z)).q = Real.exp (2*s) • (g z).q := rfl
  rw [e,gradient_smul,scaled_b,first_mul,raised_mul₁,raised_mul₂,← mul_smul]
  change (size (-(2*s)) * size (2*s)) • _ = _
  rw [size_cancel,one_smul]

theorem scaled_ric (s : ℝ) (z : Q) :
    (g (rescale (2*s) z)).ric = size (-(2*s)) * (g z).ric := by
  rw [Metric.ric,scaled_b,scaled_connection,scale_pair,Metric.ric]

theorem lie_size (s : ℝ) (X : Vec R) (q : Tensor R) :
    lie chart X (size s • q) = size s • lie chart X q := by
  have d (i : I) : chart.d i (size s) = 0 := Derivation.map_algebraMap _ _
  funext i j
  simp only [lie,Pi.smul_apply,smul_eq_mul,Derivation.leibniz,d,mul_zero,add_zero,mul_sum]
  exact sum_congr rfl fun l _ => by ring

#print axioms scaled_b
#print axioms scaled_v
#print axioms scaled_connection
#print axioms scaled_ric
end ADM.Quantum.EinsteinKinetic
