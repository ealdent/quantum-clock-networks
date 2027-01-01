import ClockFlow.Detuning

/-! A sufficient local law for the full detuning test. The metric
postulate is a bound on a commutator, with no parameterized motion.
D may be unbounded and is defined only on its real linear domain. -/
noncomputable section
namespace ClockFlow.Local
open Module Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Law (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  dom : Submodule ℝ E
  D : dom →ₗ[ℝ] E
  herm : ∀ x y : dom, inner ℝ (D x) (y:E) = inner ℝ (x:E) (D y)

namespace Law
variable (L : Law E)

def square (y h : E) :=
  ∃ x z : L.dom, (x:E) = y ∧ (z:E) = L.D x ∧ L.D z = h

structure Weight (L : Law E) (t : ℝ) where
  G : End ℝ E
  B : End ℝ E
  symm : G.IsSymmetric
  stable : ∀ x : L.dom, G x ∈ L.dom
  energy : ∀ x : L.dom, L.D ⟨G x,stable x⟩ = G (L.D x) + t • B (G x)
  commute : ∀ x, B (G x) = G (B x)
  small : ∀ x, ‖B x‖ ≤ ‖x‖

namespace Weight
variable {L : Law E} {t : ℝ} (M : L.Weight t)

def push (x : L.dom) : L.dom := ⟨M.G x,M.stable x⟩

theorem first (x : L.dom) :
    M.G (L.D x) = L.D (M.push x) - t • M.B (M.G x) := by
  rw [push,M.energy,add_sub_cancel_right]

theorem second (x : L.dom) : L.D (M.push (M.push x)) =
    M.G (L.D (M.push x) + t • M.B (M.G x)) := by
  rw [map_add,map_smul,← M.commute]
  exact M.energy _

theorem cross (t : ℝ) (u v : E) :
    inner ℝ (u+t • v) (u-t • v) = ‖u‖^2-t^2*‖v‖^2 := by
  rw [inner_add_left,inner_sub_right,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [real_inner_comm u v]
  ring

theorem bound {y h : E} (q : L.square y h) :
    -(t^2)*‖M.G y‖^2 ≤ inner ℝ (M.G y) (M.G h) := by
  obtain ⟨x,z,rfl,e,rfl⟩ := q
  have r : inner ℝ (M.G x) (M.G (L.D z)) =
      inner ℝ (L.D (M.push (M.push x))) (z:E) := by
    rw [L.herm,← M.symm]
    rfl
  rw [r,M.second,M.symm,e,M.first,cross]
  have b := pow_le_pow_left₀ (norm_nonneg _) (M.small (M.G x)) 2
  linarith [mul_le_mul_of_nonneg_left b (sq_nonneg t),sq_nonneg ‖L.D (M.push x)‖]

end Weight
end Law
end ClockFlow.Local
