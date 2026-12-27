import Formal.ClockLampFramePreserve

/-!
Three phase classes suffice in arbitrary finite dimension.
Allow any magnitudes, repeated classes, empty classes and
vanishing coefficients. No clock spectrum is assumed here.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

theorem classes (w : I → ℂ) (g : I → Fin 3) (t : Fin 3 → ℂ)
    (l : ∀ j, Complex.normSq (t j) = 1) :
    ∃ (A : Type) (_ : Fintype A) (p : Pattern A I), Fintype.card A ≤ 4*2^Fintype.card I ∧
      p.Complete ∧ p.gain w (changePhase w g t) = LampLimit.edge w (changePhase w g t) := by
  obtain ⟨B,_,q,c,n,h,d⟩ := groups w g univ
  have b : Balanced c (c*t) := by
    intro i
    rw [Pi.mul_apply,Complex.normSq_mul,l,mul_one]
  obtain ⟨p,r,e⟩ := core c _ b
  have s := complete g p q r (fun i j => d i (mem_univ _) j (mem_univ _))
  refine ⟨Four × B,inferInstance,expand g p q,?_,s,equality g p q w c t h r s e⟩
  rw [card_univ] at n
  rw [Fintype.card_prod,show Fintype.card Four = 4 by decide]
  exact Nat.mul_le_mul_left _ n

def possible (u v : I → ℂ) :=
  {s | ∃ (A : Type) (_ : Fintype A) (p : Pattern A I), p.Complete ∧ p.gain u v = s}

theorem maximum (w : I → ℂ) (g : I → Fin 3) (t : Fin 3 → ℂ)
    (l : ∀ j, Complex.normSq (t j) = 1) :
    IsGreatest (possible w (changePhase w g t)) (LampLimit.edge w (changePhase w g t)) := by
  obtain ⟨A,_,p,_,r,e⟩ := classes w g t l
  refine ⟨⟨A,_,p,r,e⟩,?_⟩
  rintro _ ⟨B,_,q,h,rfl⟩
  refine q.limit h _ _ (same _ _ ?_)
  intro i
  rw [changePhase,Complex.normSq_mul,l,mul_one]

end ClockNetwork.LampFrame
