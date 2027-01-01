import LocalHessianAlternating
import ChernHelicityModes

/-! # The two actual transverse and traceless tensor polarizations

This identifies the restriction of the *quadratic response*, on one
lattice ray, with a real multiple of the Chern–Simons response. It does
not determine the action on general metrics, or even the coefficients
on other rays. -/
noncomputable section
namespace ADM.Quantum.LocalHessian
open TorusSpace Wheeler HJ
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value
open Chern.Helicity (direction circular quadrature shear hessian hessian_mode direction_sine)
open ShiftBound (partner partner_eval)

def axisLabel : Lattice := ![1,0,0]
def amplitudes (a c : ℝ) : J → ℝ := pack (shear a c,0)

theorem axis_nonzero : axisLabel ≠ 0 := by
  intro e
  have h : (1:ℤ) = 0 := congrFun e 0
  exact one_ne_zero h

theorem axis_sine (k : ℕ) : S axisLabel 0 k = mode k := by
  apply eval_ext
  intro x
  simp [S_eval,mode_eval,phase,axisLabel,Fin.sum_univ_three]

theorem axis_cosine (k : ℕ) : C axisLabel 0 k = partner k := by
  apply eval_ext
  intro x
  simp [C_eval,partner_eval,phase,axisLabel,Fin.sum_univ_three]

theorem split_amplitudes (a c : ℝ) :
    amplitudes a c = a • amplitudes 1 0 + c • amplitudes 0 1 := by
  funext j
  rcases j with _ | ⟨i,j⟩
  · simp [amplitudes,pack]
  fin_cases i <;> fin_cases j <;> simp [amplitudes,pack,shear,smul_eq_mul]

theorem split_direction (k : ℕ) (a b c d : ℝ) :
    direction k a b c d = profile (amplitudes a c) (C axisLabel 0 k) +
      profile (amplitudes b d) (S axisLabel 0 k) := by
  rw [axis_sine,axis_cosine]
  funext j
  rcases j with _ | ⟨i,j⟩
  · simp [direction,pack,profile,amplitudes]
  fin_cases i <;> fin_cases j <;>
    simp [direction,Chern.Helicity.tensor,quadrature,pack,profile,amplitudes,shear,add_comm]

variable {F : Q → ℝ} {B : Module.End ℝ (Fields J)} (h : HasLocal F B)
    (hc : Cover F) (hs : Scale F)

include h hc hs

theorem tensor_response {k : ℕ} (hk : 0 < k) (a b c d : ℝ) :
    response B (direction k a b c d) =
      (k:ℝ)^3 * ((a*d-b*c) * response B (circular 1 1)) := by
  have hr {l : ℕ} (hl : 0 < l) (x y z w : ℝ) :
      response B (direction l x y z w) = (l:ℝ)^3 * ((x*w-y*z) *
        channel B axisLabel 0 (amplitudes 1 0) (amplitudes 0 1)) := by
    rw [split_direction,split_amplitudes x z,split_amplitudes y w]
    exact plane_response h hc hs axis_nonzero 0 _ _ _ _ _ _ hl
  rw [hr hk,circular,hr (l := 1) one_pos]
  norm_num

theorem proportional {k : ℕ} (hk : 0 < k) (a b c d : ℝ) :
    response B (direction k a b c d) =
      (response B (circular 1 1) / 2) * hessian (direction k a b c d) := by
  rw [tensor_response h hc hs hk,hessian_mode]
  ring

theorem linear_zero {k : ℕ} (hk : 0 < k) {a b c d : ℝ} (he : a*d-b*c = 0) :
    response B (direction k a b c d) = 0 := by
  rw [tensor_response h hc hs hk,he,zero_mul,mul_zero]

theorem sine_zero {k : ℕ} (hk : 0 < k) (a b : ℝ) :
    response B (polarizedMode k a b) = 0 := by
  rw [← direction_sine]
  exact linear_zero h hc hs hk (by ring)

theorem opposite {k : ℕ} (hk : 0 < k) :
    response B (circular k (-1)) = -response B (circular k 1) := by
  rw [circular,circular,tensor_response h hc hs hk,tensor_response h hc hs hk]
  ring

theorem no_joint_decay {k : ℕ} (hk : 0 < k) :
    ¬ (deriv (deriv (ray F (circular k 1))) 0 < 0 ∧
       deriv (deriv (ray F (circular k (-1)))) 0 < 0) := by
  rw [(h.second _).deriv,(h.second _).deriv,← response,← response,opposite h hc hs hk]
  intro e
  exact (not_lt_of_ge e.1.le) (neg_lt_zero.mp e.2)

#print axioms proportional
#print axioms linear_zero
#print axioms sine_zero
#print axioms opposite
#print axioms no_joint_decay
end ADM.Quantum.LocalHessian
