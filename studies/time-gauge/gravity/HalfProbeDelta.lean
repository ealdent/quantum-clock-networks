import HalfDualJetBase

/-! # Counting derivatives by commutation with a test function

These identities need no continuity or linearity assumption on F.
They apply before integrating, uniformly in the metric and the scalar.
-/
noncomputable section
namespace ADM.Quantum.Half.Dual
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 205000
set_option maxHeartbeats 940000

variable (t : R) (F G : R → R) (b : R) (k : ℕ) (u : R)

theorem top_succ :
    (delta t)^[k+1] F u = (delta t)^[k] F (t*u) - t * (delta t)^[k] F u := by
  rw [Function.iterate_succ_apply']
  rfl

theorem top_add :
    (delta t)^[k] (fun x => F x + G x) u =
      (delta t)^[k] F u + (delta t)^[k] G u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => rw [top_succ,top_succ,top_succ,ih,ih]; ring

theorem top_mul :
    (delta t)^[k] (fun x => b * F x) u = b * (delta t)^[k] F u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => rw [top_succ,top_succ,ih,ih]; ring

theorem top_extend {k l : ℕ} (hkl : k ≤ l) (he : (delta t)^[k] F = 0) :
    (delta t)^[l] F = 0 := by
  induction l, hkl using Nat.le_induction with
  | base => exact he
  | succ l _ ih => funext x; rw [top_succ,ih]; simp

theorem top_deriv (i : Fin 3) :
    (delta t)^[k+1] (fun x => chart.d i (F x)) u =
      chart.d i ((delta t)^[k+1] F u) +
      ((k+1 : ℕ) : ℝ) • (chart.d i t * (delta t)^[k] F u) := by
  induction k generalizing u with
  | zero =>
    simp only [top_succ,Function.iterate_zero_apply,map_sub,Derivation.leibniz,
      smul_eq_mul,Nat.cast_one,zero_add,one_smul]
    ring
  | succ k ih =>
    rw [top_succ t _ (k+1),ih,ih,top_succ t F (k+1),map_sub,Derivation.leibniz,
      smul_eq_mul,smul_eq_mul,top_succ t F k u]
    apply eval_ext
    intro x
    simp only [map_sub,map_mul,map_add,map_smul,smul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring

theorem top_d_zero (i : Fin 3) (e : (delta t)^[k] F = 0) :
    (delta t)^[k+1] (fun x => chart.d i (F x)) = 0 := by
  funext x
  rw [top_deriv,top_extend t F (Nat.le_succ k) e,e]
  simp

theorem top_d_lead (i : Fin 3) (e : (delta t)^[k+1] F = 0)
    (v : ∀ x, (delta t)^[k] F x = (k.factorial : ℝ) • (chart.d i t ^ k * x)) :
    (delta t)^[k+1] (fun x => chart.d i (F x)) u =
      ((k+1).factorial : ℝ) • (chart.d i t ^ (k+1) * u) := by
  rw [top_deriv,e,Pi.zero_apply,map_zero,zero_add,v,Nat.factorial_succ,Nat.cast_mul,
    mul_smul,pow_succ,mul_smul_comm,mul_left_comm]
  simp only [mul_comm,mul_assoc]

#print axioms top_add
#print axioms top_mul
#print axioms top_extend
#print axioms top_deriv
#print axioms top_d_zero
#print axioms top_d_lead
end ADM.Quantum.Half.Dual
