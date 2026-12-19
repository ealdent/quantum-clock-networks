import Formal.ClockFlagAllRows

/-!
Exact invariant-observer theorem. Any nonzero preparation
strength forces a local Hermitian effect to be scalar if it
commutes with the interacting Hamiltonian, even off the histories.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate

variable (A B : Family (ZMod d) X) (φ ψ : Source d) (G : Operator (X × X))
variable {a : ℝ} (ha : a ≠ 0)
variable (M : Operator (Window d)) (s : SymmetricOp M)

include ha s
theorem scalar_iff :
    Commute (Offset.joint A B φ ψ (Witness.joined G 0) a) (lift M X) ↔
      ∃ c : ℂ, ∀ w, M w = c • w := by
  constructor
  · intro e
    have k := shared A B M φ ψ s (remove_free A B M φ ψ G ha e)
    obtain ⟨c,_,r⟩ := on_labels A B M s k
    exact ⟨conj c,exhaustive M s r A B k⟩
  rintro ⟨c,r⟩
  have h (u : Space d X → ℂ) : lift M X u = c • u := by
    funext t
    exact congrFun (r (part u t.1 t.2.1.1 t.2.1.2.1 t.2.2.1)) (t.2.1.2.2,t.2.2.2)
  apply LinearMap.ext
  intro u
  rw [Module.End.mul_apply,Module.End.mul_apply,h,h,map_smul]

omit s in
theorem invariant_effect {r : ℕ} [NeZero r] (Q : Meter r (Window d)) (k : ZMod r)
    (e : Commute (Offset.joint A B φ ψ (Witness.joined G 0) a) (lift (effect Q k) X)) :
    ∃ c : ℝ, ∀ u : Space d X → ℂ, observe Q 1 u k = c*weight u := by
  obtain ⟨c,j⟩ := (scalar_iff A B φ ψ G ha _ (hermitian Q k)).mp e
  refine ⟨c.re,fun u => ?_⟩
  have h : lift (effect Q k) X u = c • u := by
    funext t
    exact congrFun (j (part u t.1 t.2.1.1 t.2.1.2.1 t.2.2.1)) (t.2.1.2.2,t.2.2.2)
  rw [← probability,h,Selection.dot_scale_r,dot_self,Complex.mul_re]
  simp

end ClockNetwork.Flag
