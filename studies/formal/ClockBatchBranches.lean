import Formal.ClockBatchAttenuation

/-!
A countable terminal report may pool distinct finite
paths with different lengths and offsets. Work with
the explicit assumption that each path is represented
by a positive binary effect on those fresh inputs.
No uniform length bound is needed for the obstruction.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Batch
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

variable {K : Type} {X : K → Type} [∀ k, Fintype (X k)] {r : (k : K) → X k → ℝ}
variable {A : (k : K) → Operator (X k → Z)}

def report (A : (k : K) → Operator (X k → Z)) (F : Z → ℝ) (ρ : Mat Z)
    (r : (k : K) → X k → ℝ) (d : Z → ℂ) (f : Bool) (k : K) :=
  chance (A k) F ρ (r k) d f

theorem each (h : State ρ) (a : ∀ k, Effect (A k)) (p : UnitPhases d)
    (m : Summable (report A F ρ r d f)) (b : ∑' k, report A F ρ r d f k = 0) (k : K) :
    chance (A k) F ρ (r k) d f = 0 := by
  have u (i : K) : 0 ≤ report A F ρ r d f i :=
    (Frozen.interval (prepared h (unit _ _ _ p)).positive (a i)).1
  exact le_antisymm ((m.le_tsum k (fun i _ => u i)).trans_eq b) (u k)

theorem path (h : State ρ) (a : ∀ k, Effect (A k))
    (m : ∀ d, UnitPhases d → Summable (report A F ρ r d (!f)))
    (b : ∀ d, UnitPhases d → ∑' k, report A F ρ r d (!f) k = 0)
    (p : UnitPhases d) (u : 0 < ∑' k, report A F ρ r d f k) :
    ∃ k, Enough F ρ (Fintype.card (X k)) ∧ 0 < report A F ρ r d f k := by
  have e : ∃ k, 0 < report A F ρ r d f k := by
    by_contra! g
    exact u.not_ge (tsum_nonpos g)
  obtain ⟨k,l⟩ := e
  refine ⟨k,?_,l⟩
  have w := lower h (a k) (s₀:=r k) (F:=F) (f:=f)
    (fun z g => each h a g (m z g) (b z g) k) p l
  exact w

theorem impossible (h : State ρ) (a : ∀ k, Effect (A k)) (g : Stable F ρ univ)
    (p : UnitPhases d) (m : Summable (report A F ρ r d f))
    (b : ∑' k, report A F ρ r d f k = 0) (e : Bool) :
    ∑' k, report A F ρ r d e k = 0 := by
  have u : report A F ρ r d e = 0 := funext fun k =>
    even_known h g (a k) p (r k) f e (each h a p m b k)
  rw [u];simp

end ClockNetwork.Batch
