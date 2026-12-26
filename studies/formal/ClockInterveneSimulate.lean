import Formal.ClockInterveneRemainder

/-! One fixed finite stationary handoff with an outside register, followed by a single energy-conserving delivery channel, recovers all conserving readouts on an integer grid. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Bridge
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
variable (P Q : A → ℝ) (F : B → ℝ) (t : ℝ)
variable (E : X → ℝ)
variable [Fintype X] [Fintype Z] [Fintype D]

/-- At the handoff only the link is turned. The second delivery
cannot act on the clocks. Their turns can be made on receipt of the meters. -/
def later (r : Table (A × X × Z)) (V : Send (X × Z) B D) (q : Question m) :=
  Pulse.kick (fun x => Pulse.wave (phase P Q t q x.1))
    (emit (Pulse.kick (fun x => Pulse.wave (t*q.1.val*E x.2.1)) r) V)

theorem timing (r : Table (A × X × Z)) (V : Send (X × Z) B D) (q : Question m) :
    later P Q t E r V q = emit (switched P Q E t r q) V := by
  funext i j
  simp only [later,switched,emit,drive,Pulse.kick,Function.comp_apply,factor,map_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [Fintype A] [Fintype B]
def bench (ρ : Table A) (τ : Table B) (q : Question m) := tensor (drive P Q t q ρ) τ

omit [Fintype X] [Fintype D] in
theorem stationary_copy {ρ : Table A} {τ : Table B} (s : State ρ) (b : State τ)
    (R : Z → ℝ) (f : ℝ → Z) (g : compatible (P + Q) R f t ρ) :
    let H := P + Q
    let K := link H R f
    ∃ (r : Table (A × Set.range H × Z)) (U : Type) (_ : Fintype U)
      (V : Send (Set.range H × Z) B U) (G : U → ℝ),
      State r ∧ Invariant (sumLaw H (combined H R f)) r ∧
      Isometry V ∧ Conserves (combined H R f) F G V ∧
      ∀ m : ℕ, ∀ q : Question m,
        later P Q t K r V q = cut (sumLaw H F) (bench P Q t ρ τ q) ∧
        ∀ W : Table (A × B), Invariant (sumLaw H F) W →
          weight (later P Q t K r V q) W = weight (bench P Q t ρ τ q) W := by
  intro H K
  let c := split H R f
  obtain ⟨U,j,V,G,u,h,l⟩ := c.delivery F b
  refine ⟨_,U,j,V,G,c.state s,c.stationary _,u,h,?_⟩
  intro m q
  have w : later P Q t K (c.start ρ) V q = cut (sumLaw H F) (bench P Q t ρ τ q) := by
    rw [timing,rotation H R f P Q s.gram g q,l]
    rfl
  refine ⟨w,?_⟩
  intro W a
  rw [w,invariant_read a]
end Bridge
end Decision

end ClockNetwork.Intervene.Visibility
