import Formal.ClockWallSplit

/-!
Project each blank configuration onto the product of the local input
states. Motion bounds the gradient of those complex amplitudes on the
space of wall positions and colors. The result works for pinned inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable {B : Type} [Fintype B] (F : Board (graph n) B) (h : Program.Field (ZMod n))
variable (e : (n:ZMod q) ≠ 0) (u : Wave n q B)

def beta (r : Index n q) := component h (sheet u r.2) r.1

def omitted := mass u - ∑ c, Program.norm (sheet u c)

def perColor (v : Program.Wave (graph n) B) :=
  (∑ p, labor (run F p) (v p)) + fieldCost h v

omit [Fintype B] in
theorem beta_bound : kinetic (beta h u) ≤ ∑ p, kinetic (seeds (u p)) := by
  simp only [kinetic,weight,delta]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun r _ => ?_
  have k := cauchy (init h) (fun p => seeds (u p) r - seeds (u p) (r-1))
  rw [init_unit,one_mul] at k
  simp only [dot,mul_sub,sum_sub_distrib] at k
  exact k

include e
theorem omitted_nn : 0 ≤ omitted u := by
  rw [omitted, mass]
  simp only [Program.norm]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_sub_distrib]
  exact sum_nonneg fun p _ => mass_difference e (u p)

theorem field_budget :
    ∑ c, fieldCost h (sheet u c) ≤ field h u := by
  unfold fieldCost field
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  rw [sum_comm]
  exact fiber_le e (fun z => Complex.normSq (checkInput h u p i b z))
    (fun _ => Complex.normSq_nonneg _)

theorem joint_lower :
    omitted u + (∑ c, perColor F h (sheet u c)) + kinetic (beta h u) ≤ joint F h u := by
  have z := sum_le_sum (s:=univ) fun p _ => single_lower (run F p) e (u p)
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib] at z
  have d : omitted u + (∑ p, ∑ c, labor (run F p) (sheet u c p)) +
      (∑ p, kinetic (seeds (u p))) ≤ ∑ p, energy (run F p) (u p) := by
    simp only [omitted,mass,Program.norm]
    conv_lhs => lhs; lhs; rhs; rw [sum_comm]
    exact z
  unfold perColor joint
  rw [sum_add_distrib]
  conv_lhs => lhs; rhs; lhs; rw [sum_comm]
  linarith [beta_bound h u,field_budget h e u]

end ClockNetwork.Wall
