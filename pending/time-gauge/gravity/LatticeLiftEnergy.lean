import ADMVolume
import ADMBridge

/-! # The unsmeared vacuum constraint after shifting by the volume covector -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1000000

def initial (z : Q) (c : ℝ) (P : Tensor R) (h : Sym P) : State R :=
  ⟨c • (volumeCovector z 1).1 + P, by
    intro i j
    simp only [Pi.add_apply,Pi.smul_apply,volume_symmetric z 1 i j,h i j],
    0,0,0,0⟩

theorem shifted_pair (z : Q) (f : R) (P : Tensor R) :
    pair (f • (g z).b + P) (both (g z).q (f • (g z).b + P)) =
    3*f^2 + 2*f*pair (g z).q P + pair P (both (g z).q P) := by
  rw [both_add,both_mul,(g z).lower_inverse,add_pair,scale_pair,pair_add,pair_add,
    pair_mul,pair_mul,pair_both (g z).q (g z).b P (g z).sq,(g z).lower_inverse,
    pair_comm (g z).b (g z).q,(g z).trace_dim,pair_comm P (g z).q]
  ring

theorem initial_energy (z : Q) (c : ℝ) (P : Tensor R) (h : Sym P) :
    (g z).energy (initial z c P h) (minimal (3*c^2/16)) =
    (g z).w * (pair P (both (g z).q P) - half R * (pair (g z).q P)^2) -
      (c/2:ℝ) • pair (g z).q P - (g z).v * (g z).ric := by
  have kg : (g z).normGrad (initial z c P h) = 0 := by
    have e : outer (grad chart (0:R)) (grad chart (0:R)) = 0 := by
      funext i j
      simp [outer,grad]
    exact (congrArg (pair (g z).b) e).trans (pair_zero _)
  have mom : (initial z c P h).P = (c • (half R * (g z).v)) • (g z).b + P := by
    simp only [initial,volumeCovector,one_mul,smul_assoc]
  rw [Metric.energy,Metric.kinetic,Metric.tau,mom,kg,shifted_pair,pair_add,pair_mul,
    (g z).trace_dim]
  simp only [initial,minimal,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,add_zero]
  apply eval_ext
  intro x
  have e := congrArg (eval x) (g z).volume
  rw [map_mul,map_one] at e
  simp only [map_mul,map_add,map_sub,map_pow,map_ofNat,map_smul,smul_eq_mul]
  rw [show eval x (half R) = 1 / 2 from rfl,show eval x (constR R (1/2)) = 1 / 2 from rfl,
    show eval x (constR R (3*c^2/16)) = 3*c^2/16 from rfl]
  linear_combination (-3/8*c^2*eval x (g z).v-c/2*eval x (pair (g z).q P)) * e

#print axioms shifted_pair
#print axioms initial_energy
end ADM.Quantum.LatticeLift
