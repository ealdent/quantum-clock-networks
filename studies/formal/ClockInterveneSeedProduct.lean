import Formal.ClockInterveneSeedAverage

/-! The two suppliers can prepare product states conditional on one classical draw. Only the averaged state has to be stationary. No draw is revealed to either detector. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
namespace Seed
open Internal Bridge
variable {I J O : Type} {m : ℕ}
variable [Fintype A] [Fintype B] [Fintype I]

/-- A shared variable and arbitrary, possibly mixed conditional preparations. -/
def mixture (S : Table (A × B)) (p : I → ℝ) (ρ : I → Table A) (τ : I → Table B) :=
  Prob p ∧ (∀ i, State (ρ i)) ∧ (∀ i, State (τ i)) ∧
  ∀ x y, S x y = ∑ i, (p i:ℂ) * (ρ i x.1 y.1 * τ i x.2 y.2)

def costAtMost (S : Table (A × B)) (k : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (ρ : I → Table A) (τ : I → Table B),
    Fintype.card I ≤ k ∧ mixture S p ρ τ

def turn (H : A → ℝ) (ρ : Table A) (t : ℝ) :=
  Pulse.kick (fun x => Pulse.wave (t * H x)) ρ

theorem turning {ρ : Table A} (s : State ρ) (H : A → ℝ) (t : ℝ) :
    State (turn H ρ t) := Pulse.valid (fun _ => Pulse.wave_unit _) s

omit [Fintype A] [Fintype B] in
theorem turn_entry (H : A → ℝ) (F : B → ℝ) (ρ : Table A) (τ : Table B)
    (t : ℝ) (x y : A × B) :
    turn H ρ t x.1 y.1 * turn F τ t x.2 y.2 =
      Pulse.wave (t * (sumLaw H F x - sumLaw H F y)) * tensor ρ τ x y := by
  simp only [turn,Pulse.kick,sumLaw,tensor,withProgram,ratio]
  rw [show t * (H x.1 + F x.2 - (H y.1 + F y.2)) =
    (t*H x.1-t*H y.1) + (t*F x.2-t*F y.2) by ring,Pulse.wave_add]
  ring

variable [Nonempty I]
def equal (I : Type) [Fintype I] (_ : I) : ℝ := (Fintype.card I:ℝ)⁻¹

theorem fair : Prob (equal I) := by
  have e : (Fintype.card I:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact ⟨fun _ => by unfold equal; positivity,by simp [equal,e]⟩

theorem realize (H : A → ℝ) (F : B → ℝ) {ρ : Table A} {τ : Table B}
    (r : State ρ) (s : State τ) (t : I → ℝ)
    (h : ∀ x y, tensor ρ τ x y ≠ 0 → sumLaw H F x ≠ sumLaw H F y →
      erases t (sumLaw H F x - sumLaw H F y)) :
    mixture (cut (sumLaw H F) (tensor ρ τ)) (equal I)
      (fun i => turn H ρ (t i)) (fun i => turn F τ (t i)) := by
  refine ⟨fair,fun _ => turning r _ _,fun _ => turning s _ _,fun x y => ?_⟩
  simp only [turn_entry,equal,ofReal_inv,ofReal_natCast,← mul_sum,← sum_mul,cut]
  by_cases a : sumLaw H F x = sumLaw H F y
  · simp [a,Pulse.wave]
  by_cases b : tensor ρ τ x y = 0
  · simp [a,b]
  simp only [if_neg a,show ∑ i, Pulse.wave (t i * (sumLaw H F x - sumLaw H F y)) = 0 from
    h x y b a,zero_mul,mul_zero]

theorem common (H : A → ℝ) (F : B → ℝ) :
    ∃ (I : Type) (_ : Fintype I) (t : I → ℝ),
      Fintype.card I = 2^(gaps (sumLaw H F)).card ∧
      ∀ (ρ : Table A) (τ : Table B), State ρ → State τ →
        mixture (cut (sumLaw H F) (tensor ρ τ)) (equal I)
          (fun i => turn H ρ (t i)) (fun i => turn F τ (t i)) := by
  obtain ⟨I,i,n,t,b,h⟩ := all_gaps (sumLaw H F)
  exact ⟨I,i,t,b,fun ρ τ r s => realize H F r s t (fun x y _ => h x y)⟩
end Seed
end Decision

end ClockNetwork.Intervene.Visibility
