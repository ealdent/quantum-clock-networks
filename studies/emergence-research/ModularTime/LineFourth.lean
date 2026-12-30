import ModularTime.LineTurn

noncomputable section
namespace ModularTime.HiddenLine
open Set Real Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {K X S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

variable {D : Table X K}

namespace Table

def k (D : Table X K) (s t : X) := ⟪D.b s,D.v t⟫_ℝ
def base (D : Table X K) (s t : X) :=
  (D.A s + D.A t) (D.v s + D.v t)

def active (D : Table X K) (s t : X) := D.k s t * D.k t s ≠ 0

def recover (D : Table X K) (a : X → X → ℝ) (s t : X) :=
  (a s t - ‖D.base s t‖^2 - D.k s t^2 - D.k t s^2)/(2 * (D.k s t * D.k t s))

end Table

namespace Realization
variable (R : Realization D H)

def fourth (s t : X) := ‖((R.P s + R.P t)^2) (R.W D.g)‖^2

theorem parts (s t : X) :
    ((R.P s + R.P t)^2) (R.W D.g) = R.W (D.base s t) +
      (D.k s t • R.h s + D.k t s • R.h t) := by
  rw [sq,ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.add_apply,R.prepares,R.prepares,← map_add,R.project,R.project]
  simp only [Table.base,ContinuousLinearMap.add_apply,map_add,Table.k,inner_add_right,
    Table.v,D.clear,zero_add,add_zero]
  abel

theorem formula (s t : X) : R.fourth s t =
    ‖D.base s t‖^2 + D.k s t^2 + D.k t s^2 + 2*(D.k s t*D.k t s)*kernel R.h s t := by
  rw [fourth,R.parts,norm_add_sq_real,R.W.norm_map,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,R.hidden,R.hidden,norm_add_sq_real,
    real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,R.normalized,R.normalized,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs,kernel]
  ring

theorem recover (s t : X) (e : D.active s t) : D.recover R.fourth s t = kernel R.h s t := by
  rw [Table.recover,R.formula,div_eq_iff (mul_ne_zero (by norm_num) e)]
  ring

theorem agree [TopologicalSpace X] {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] (R' : Realization D H') (a : R.fourth = R'.fourth)
    (dense : ∀ s, Dense {t | D.active s t}) (f : Continuous R.h) (g : Continuous R'.h) :
    kernel R.h = kernel R'.h := by
  funext s t
  have c : IsClosed {t | kernel R.h s t = kernel R'.h s t} :=
    isClosed_eq (continuous_const.inner f) (continuous_const.inner g)
  have k : {t | D.active s t} ⊆ {t | kernel R.h s t = kernel R'.h s t} := by
    intro r p
    change D.active s r at p
    change kernel R.h s r = kernel R'.h s r
    rw [← R.recover s r p,← R'.recover s r p,a]
  exact closure_minimal k c (dense s t)

end Realization

end ModularTime.HiddenLine

