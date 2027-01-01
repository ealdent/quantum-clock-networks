import TensorFormBilinear
import LatticeTTBasis
import LatticeTTSquare

/-! # Recovering the operator on all tensor phases and lattice directions -/
noncomputable section
namespace ADM.Quantum.TensorForm
open TorusSpace Wheeler LatticeTT HJ.Sample Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

open LocalHessian (sine sine_eval phase)
variable {p : Lattice} {A : Tensor ℝ} {z : ℂ}

theorem mode_phase (p : Lattice) (A : Tensor ℝ) (r : ℝ) :
    mode p A r = Real.cos r • mode p A 0 + Real.sin r • mode p A (Real.pi/2) := by
  have h : sine p r = Real.cos r • sine p 0 + Real.sin r • sine p (Real.pi/2) := by
    apply eval_ext
    intro x
    rw [map_add,map_smul,map_smul,sine_eval,sine_eval,sine_eval,add_zero,Real.sin_add_pi_div_two,
      Real.sin_add,smul_eq_mul,smul_eq_mul]
    ring
  funext j
  rcases j with _|⟨i,j⟩
  · change (0:R) = Real.cos r • (0:R) + Real.sin r • (0:R)
    simp
  change A i j • sine p r = Real.cos r • (A i j • sine p 0) +
    Real.sin r • (A i j • sine p (Real.pi/2))
  rw [h,smul_add,smul_comm (A i j) (Real.cos r),smul_comm (A i j) (Real.sin r)]

theorem mode_reverse (p : Lattice) (A : Tensor ℝ) (r : ℝ) :
    mode (-p) A (-r) = -mode p A r := by
  have h : sine (-p) (-r) = -sine p r := by
    apply eval_ext
    intro x
    rw [sine_eval,map_neg,sine_eval,← Real.sin_neg]
    simp [phase,add_comm]
  funext j
  rcases j with _|⟨i,j⟩
  · exact (neg_zero : -(0:R) = 0).symm
  change A i j • sine (-p) (-r) = -(A i j • sine p r)
  rw [h,smul_neg]

def component (hz : 0 ≤ z.re) (k : ℝ) : Submodule ℝ (Fields J) where
  carrier := {v | ∀ w, form hz v w = symbol z k * (pairing v w : ℂ)}
  zero_mem' := by simp
  add_mem' := by
    intro u v h g w
    rw [map_add,LinearMap.add_apply,h w,g w,map_add,LinearMap.add_apply,Complex.ofReal_add,mul_add]
  smul_mem' := by
    intro r v h w
    rw [map_smul,LinearMap.smul_apply,h w,map_smul,LinearMap.smul_apply,
      smul_eq_mul,Complex.ofReal_mul,Complex.real_smul,mul_left_comm]

theorem forward_mode (hz : 0 ≤ z.re) (hp : Forward p) (ha : TT p A) (r : ℝ) :
    mode p A r ∈ component hz (freq p) := by
  have e (j : Fin 2) : mode p A (shift j) ∈ component hz (freq p) := by
    rw [mode_expand (forward_ne hp) ha]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    intro w
    exact exact_vector w z (⟨p,hp⟩,i,j)
  rw [mode_phase]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (e 0)) (Submodule.smul_mem _ _ (e 1))

theorem all_modes (hz : 0 ≤ z.re) (hp : p ≠ 0) (ha : TT p A) (r : ℝ) :
    mode p A r ∈ component hz (freq p) := by
  by_cases h : Forward p
  · exact forward_mode hz h ha r
  have ht : TT (-p) A := by
    refine ⟨ha.1,ha.2.1,?_⟩
    intro j
    simp only [Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,ha.2.2 j,neg_zero]
  have e := forward_mode hz (not_not.mp (mt (forward_iff hp).mpr h)) ht (-r)
  rw [mode_reverse,show freq (-p) = freq p by simp [freq,freqSq],neg_mem_iff] at e
  exact e

theorem standing (hz : 0 ≤ z.re) (hp : p ≠ 0) (ha : TT p A) (r : ℝ) (w : Fields J) :
    response z (mode p A r) w = symbol z (freq p) * (pairing (mode p A r) w:ℂ) :=
  all_modes hz hp ha r w

#print axioms mode_phase
#print axioms all_modes
#print axioms standing

end ADM.Quantum.TensorForm
