import Formal.ClockOffsetJointSharp

/-!
A strict crossing is necessary and sufficient for the
desired stationary experiment to be the unique ground
ray. At equality a perpendicular competitor ties it.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Selection
variable (A B : Family (ZMod d) X) (φ ψ : Source d) (F : Operator (Device d X)) (a : ℝ)
def selects (E : ℝ) := ∀ u, value A B φ ψ F a u ≤ E * weight u ↔
  ∃ c : ℂ, u = c • prepare A B φ ψ

variable {E b : ℝ} (s : Conserving A B F E) (f : Lower F b) (ha : 0 ≤ a)
variable (h : weight φ = 1) (k : weight ψ = 1) (q : Profile)
include s f ha h k

theorem only_ground (p : E < b+a*q.level) : selects A B φ ψ F a E := by
  intro u
  constructor
  · intro e
    have g := joint_bound A B φ ψ F a s f ha h k q u
    have w := (ground A B φ ψ h k).1
    have r : (b+a*q.level-E) * weight (removed (prepare A B φ ψ) u) ≤ 0 := by
      rw [removed_mass _ _ w]
      linarith only [g,e]
    have z := nonpos_of_mul_nonpos_right r (sub_pos.mpr p)
    exact ⟨_,sub_eq_zero.mp ((weight_zero _).mp (le_antisymm z (weight_nn _)))⟩
  rintro ⟨c,rfl⟩
  apply le_of_eq
  apply eigen_energy
  rw [Eigen,map_smul,show joint A B φ ψ F a (prepare A B φ ψ) = _
    from target_sector A B φ ψ F a s h k,smul_comm]

theorem crossover (v : Device d X → ℂ) (hv : weight v = 1) (e : Eigen F b v)
    (o : dot (initialState A B) v = 0) :
    selects A B φ ψ F a E ↔ E < b+a*q.level := by
  refine ⟨?_,only_ground A B φ ψ F a s f ha h k q⟩
  intro y
  by_contra! p
  obtain ⟨u,hu,w,g⟩ := competitor A B φ ψ F a s h k q v hv e o true
  have k' := w rfl
  obtain ⟨c,rfl⟩ := (y u).mp (g.trans_le (mul_le_mul_of_nonneg_right p hu.le))
  rw [dot_scale_r,dot_self,(ground A B φ ψ h k).1,Complex.ofReal_one,mul_one] at k'
  rw [k',zero_smul,show weight (0:Space d X → ℂ) = 0 by simp [weight]] at hu
  exact hu.false

end ClockNetwork.Offset
