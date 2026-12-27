import Formal.ClockOffsetPinCost

/-!
Pinning both source wires determines one ray of policies.
The statement allows zero amplitudes and arbitrary complex
phases, so forced settings require no limiting argument.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {d : ℕ} [NeZero d]

variable (φ ψ : Source d) (z : Policy d)
def inputs := pairWave φ ψ

omit [NeZero d] in
theorem first_line (a : ℂ) (y : ZMod d) :
    line (a • inputs φ ψ) true y = (a*ψ y) • φ := by
  funext x
  simp [line,arrange,inputs,pairWave];ring

omit [NeZero d] in
theorem second_line (a : ℂ) (x : ZMod d) :
    line (a • inputs φ ψ) false x = (a*φ x) • ψ := by
  funext y
  simp [line,arrange,inputs,pairWave];ring

theorem pin_product (h : weight φ = 1) :
    (∀ y, ∃ a : ℂ, line z true y = a • φ) ∧
    (∀ x, ∃ b : ℂ, line z false x = b • ψ) ↔ ∃ c : ℂ, z = c • inputs φ ψ := by
  constructor
  · rintro ⟨f,g⟩
    have e : ∃ i, φ i ≠ 0 := by
      by_contra! k
      simp [weight,k] at h
    obtain ⟨i,a⟩ := e
    obtain ⟨b,hb⟩ := g i
    refine ⟨b/φ i,?_⟩
    funext p
    rcases p with ⟨x,y⟩
    obtain ⟨m,w⟩ := f y
    have e1 : z (x,y) = m*φ x := congrFun w x
    have e2 : m*φ i = b*ψ y := (congrFun w i).symm.trans (congrFun hb y)
    change z (x,y) = b/φ i * (φ x * ψ y)
    rw [e1]
    field_simp
    linear_combination φ x * e2
  rintro ⟨c,rfl⟩
  exact ⟨fun y => ⟨_,first_line φ ψ c y⟩,fun x => ⟨_,second_line φ ψ c x⟩⟩

theorem inputs_weight : weight (inputs φ ψ) = weight φ * weight ψ := by
  apply Complex.ofReal_injective
  rw [inputs,← dot_self,pair_dot,dot_self,dot_self,Complex.ofReal_mul]

end ClockNetwork.Offset
