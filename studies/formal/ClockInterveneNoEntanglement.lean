import Formal.ClockInterveneLocalMix

/-! A smaller signal with four separable qubits. An independent
preparation can be imitated by a stationary mixture of products even
when *every* proper subsystem of the copy is maximally mixed. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

def equator (z : ℂ) (i j : Bool) := attach z i * conj (attach z j) / 2

theorem equator_ok {z : ℂ} (h : z * conj z = 1) : State (equator z) := by
  constructor
  · norm_num [total,Fintype.sum_bool,equator,attach,h]
  refine ⟨Unit,inferInstance,fun i _ => scale * attach z i,?_⟩
  intro i j
  simp only [Fintype.sum_unique,map_mul,scale_real]
  rw [mul_mul_mul_comm scale,scale_sq,equator]
  ring

def paired (k : Pair) := tensor (equator (unitPhase k)) (equator (conj (unitPhase k)))
def soft (i j : Pair) : ℂ := by
  classical
  exact if ends i j then 1/4 else 0

theorem paired_ok (k : Pair) : State (paired k) :=
  tensor_state (equator_ok (unit_norm k)) (equator_ok (by
    rw [starRingEnd_self_apply,mul_comm,unit_norm]))

theorem soft_mix (i j : Pair) :
    soft i j = (∑ k : Pair, paired k i j)/4 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [soft,ends,paired,tensor,withProgram,equator,unitPhase,turn,sgn,
      low,high,attach,mul_div_assoc',div_mul_eq_mul_div] <;> ring

theorem four_mix (p q : Table Pair) : State p → State q → State (mix (1/2) p q) :=
  fun h g => mix_state h g (by norm_num) (by norm_num)

theorem soft_ok : State soft := by
  have m : soft = mix (1/2) (mix (1/2) (paired high) (paired down))
      (mix (1/2) (paired up) (paired low)) := by
    funext i j
    rw [soft_mix,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,mix,ofReal_div,ofReal_one,ofReal_ofNat,high,low,up,down]
    ring
  rw [m]
  exact four_mix _ _ (four_mix _ _ (paired_ok _) (paired_ok _))
    (four_mix _ _ (paired_ok _) (paired_ok _))

theorem soft_sparse : Sparse soft := by
  intro i j e
  by_contra h
  simp [soft,h] at e

theorem soft_diagonal : cut energy soft = uniformPair := by
  funext i j
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [cut,energy,sumLaw,charge,soft,ends,uniformPair,diagOne,low,high]

theorem rotate_soft (k i j : Pair) :
    rotate k soft i j =
      (∑ l, tensor (equator (unitPhase k * unitPhase l))
        (equator (conj (unitPhase l))) i j)/4 := by
  rw [rotate,soft_mix,← mul_div_assoc,mul_sum]
  refine congrArg (fun x : ℂ => x/4) (sum_congr rfl fun l _ => ?_)
  have u (s : Bool) : attach (unitPhase k * unitPhase l) s =
      attach (unitPhase k) s * attach (unitPhase l) s := by cases s <;> simp [attach]
  simp only [paired,tensor,withProgram,equator,u,map_mul]
  ring

end ClockNetwork.Intervene.PairTest
