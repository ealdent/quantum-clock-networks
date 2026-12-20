import Formal.ClockLampFrameResult

/-!
The two rotated components and the common unrotated tail
give exactly the three classes needed by the construction.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit

theorem ideal {α β : ℂ} (o : Setting α β) :
    ∃ (A : Type) (_ : Fintype A) (p : Pattern A (Fin 5)),
      Fintype.card A ≤ 128 ∧ p.Complete ∧
      p.gain (amplitudes 1 1) (amplitudes α β) = ceiling := by
  let g : Fin 5 → Fin 3 := ![0,1,2,2,2]
  let t : Fin 3 → ℂ := ![α,β,1]
  have m (i : Fin 3) : Complex.normSq (t i) = 1 := by
    fin_cases i <;> simp [t,o.first,o.second]
  have e : changePhase (amplitudes 1 1) g t = amplitudes α β := by
    rw [explicit,explicit]
    funext i
    fin_cases i <;> simp [changePhase,g,t,mul_comm]
  obtain ⟨A,_,p,d,h,r⟩ := classes (amplitudes 1 1) g t m
  rw [e,formula o] at r
  exact ⟨A,_,p,by simpa using d,h,r⟩

end ClockNetwork.LampFrame
