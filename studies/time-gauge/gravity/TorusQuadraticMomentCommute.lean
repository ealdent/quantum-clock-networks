import TorusQuadraticMomentMass

/-! # Exact commutator and a bound independent of the particle truncation -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Real (exp)
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c r t : ℝ} {A : Finset Site}
  {x y : Space} {n N d : ℕ} {μ : AllOcc}

theorem W_count (i : AllMode) (N : ℕ) (x : Space) :
    W N (countPlus i N x) = countPlus i N (W N x) := by
  refine lp.ext (funext fun μ => ?_)
  rw [W_apply,countPlus_apply,countPlus_apply,W_apply]
  split <;> ring

private theorem step_weight (i : Site) (h : μ.card+2 ≤ N) :
    (weight N (Pair.left i ::ₘ Pair.right i ::ₘ μ):ℂ) = (weight N μ:ℂ) + 2 := by
  rw [weight_card (by simpa only [Multiset.card_cons] using h :
    (Pair.left i ::ₘ Pair.right i ::ₘ μ).card ≤ N),weight_card (by omega : μ.card ≤ N)]
  simp only [Multiset.card_cons,Nat.cast_add,Nat.cast_one,Complex.ofReal_add,
    Complex.ofReal_one]
  ring

theorem W_link (i : Site) (N : ℕ) (x : Space) :
    W N (link i N x) - link i N (W N x) = (2:ℂ) • link i N x := by
  refine lp.ext (funext fun μ => ?_)
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,W_apply]
  rcases link_cases i μ with h|⟨ν,rfl⟩
  · rw [h N x,h N (W N x)]; ring
  rw [link_cons,link_cons,W_apply]
  split
  next h => rw [step_weight i h]; ring
  next => ring

theorem W_adjoint_link (i : Site) (N : ℕ) (x : Space) :
    W N ((link i N).adjoint x) - (link i N).adjoint (W N x) =
      (-2:ℂ) • (link i N).adjoint x := by
  refine lp.ext (funext fun μ => ?_)
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,W_apply]
  rw [link_adjoint,link_adjoint,W_apply]
  split
  next h => rw [step_weight i h]; ring
  next => ring

theorem W_block (s c : ℝ) (i : Site) (N : ℕ) (t : ℝ) (x : Space) :
    W N (block s c i N t x) - block s c i N t (W N x) =
      (Pair.B (Pair.gain s c i) t:ℂ) • ((2:ℂ) • (link i N x - (link i N).adjoint x)) := by
  simp only [block,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    map_add,map_smul,W_count]
  rw [add_sub_add_left_eq_sub,← smul_sub,add_sub_add_comm,W_link,W_adjoint_link,
    neg_smul,← sub_eq_add_neg,← smul_sub]

theorem W_block_bound (s c : ℝ) (i : Site) (N : ℕ) (t : ℝ) (x : Space) :
    ‖W N (block s c i N t x) - block s c i N t (W N x)‖ ≤
      4 * |Pair.B (Pair.gain s c i) t| * ‖W N x‖ := by
  rw [W_block,norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖ = 2 by norm_num]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (link_W i N x) (adjoint_link_W i N x)))
    (by norm_num : (0:ℝ) ≤ 2)) (abs_nonneg _)).trans_eq ?_
  ring

/-- An explicit rate depending only on the finite family of interacting sites
and the time interval. The diagonal frequencies need no separate estimate. -/
def momentRate (s c : ℝ) (A : Finset Site) (a : ℝ) : ℝ :=
  ∑ i ∈ A, 2 * |Pair.gain s c i| * (exp a + exp (3*a))

theorem W_core (s c : ℝ) (A : Finset Site) (N : ℕ) (ht : |t| ≤ a) (x : Space) :
    ‖W N (core s c A N t x) - core s c A N t (W N x)‖ ≤
      momentRate s c A a * ‖W N x‖ := by
  simp only [core,ContinuousLinearMap.sum_apply,map_sum,← Finset.sum_sub_distrib,
    momentRate,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (W_block_bound s c i N t x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h : |exp t - exp (-3*t)| ≤ exp a + exp (3*a) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
    exact add_le_add (Real.exp_le_exp.mpr (abs_le.mp ht).2)
      (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp ht).1]))
  rw [Pair.B,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),← mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * (|Pair.gain s c i| / 2))).trans_eq
    (by ring)

#print axioms W_count
#print axioms W_link
#print axioms W_adjoint_link
#print axioms W_block
#print axioms W_core
end ADM.Quantum.Osgood.Quadratic
