import ClockFlow.FullCircle
import ClockFlow.Spectator

/-! Only the scalar graph and a continuous functional calculus
enter the shifted experiment. -/
noncomputable section
namespace ClockFlow.Calibration
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U X : E ≃ₗᵢ[ℂ] E} {e : E}
open Filter Topology
variable {K : Set ℂ}

variable {f : ℝ → ℝ} {s : ℝ}

def Pair (f : ℝ → ℝ) (s : ℝ) (z w : ℂ) : Prop :=
  (z=1 ∧ w=1) ∨ ∃ x, z = phase (f x) ∧ w = phase (f (x+s))

structure Chart (K : Set ℂ) (U X : E ≃ₗᵢ[ℂ] E) (f : ℝ → ℝ) (s : ℝ) where
  p : Functions K X
  G : C(K,ℂ)
  original : ∀ x, p.act G x = U x
  graph : ∀ z w, (∃ t : K, G t = z ∧ (t:ℂ) = w) ↔ Pair f s z w

theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  have j : ‖(x:ℂ)-I‖ = ‖(x:ℂ)+I‖ := by
    rw [← norm_conj ((x:ℂ)+I)]
    simp [sub_eq_add_neg]
  rw [phase,norm_div,j,div_self (norm_ne_zero_iff.mpr (denom x))]

theorem phase_inj : Function.Injective phase := by
  intro x y d
  rw [phase,phase,div_eq_div_iff (denom x) (denom y)] at d
  apply ofReal_injective
  apply mul_right_cancel₀ (mul_ne_zero (two_ne_zero: (2:ℂ) ≠ 0) I_ne_zero)
  linear_combination d

theorem phase_ne (x : ℝ) : phase x ≠ 1 := by
  intro d
  rw [phase,div_eq_one_iff_eq (denom x)] at d
  apply I_ne_zero
  linear_combination -d/2

theorem Pair.unique {z w v : ℂ} (g : Rate f) (a : Pair f s z w) (b : Pair f s z v) :
    w = v := by
  rcases a with ⟨rfl,rfl⟩ | ⟨x,rfl,rfl⟩
  · rcases b with ⟨_,rfl⟩ | ⟨y,d,_⟩
    · rfl
    · exact (phase_ne _ d.symm).elim
  · rcases b with ⟨d,_⟩ | ⟨y,d,rfl⟩
    · exact (phase_ne _ d).elim
    · rw [g.mono.injective (phase_inj d)]

namespace Chart
variable (j : Chart K U X f s)

theorem covers (t : K) : Pair f s (j.G t) t := (j.graph _ _).mp ⟨t,rfl,rfl⟩

theorem injective (g : Rate f) : Function.Injective j.G := by
  intro u v h
  apply Subtype.ext
  have r := j.covers u
  rw [h] at r
  exact r.unique g (j.covers v)

theorem unit (u : K) : ‖j.G u‖ = 1 := by
  rcases j.covers u with ⟨v,_⟩ | ⟨x,v,_⟩
  · rw [v,norm_one]
  · rw [v,norm_phase]

include j in
theorem commutes (x : E) : X (U x) = U (X x) := by
  rw [← j.original,← j.p.id,← j.p.mul,mul_comm,j.p.mul,j.original,j.p.id]

end Chart
end ClockFlow.Calibration
