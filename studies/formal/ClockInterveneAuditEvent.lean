import Formal.ClockInterveneAuditTrade

/-! The unfiltered game as a single binary effect before the turns. The effect is used for analysis. The local gates and the prescribed label and answer readouts implement it. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Filter
open scoped Classical
variable {I : Type}
theorem diagonal_positive (u : A → ℂ) {D : Table A} (d : Positive D) :
    Positive (Pulse.kick u D) := by
  obtain ⟨J,b,f,h⟩ := d
  refine ⟨J,b,fun i j => u i * f i j,?_⟩
  intro i j
  simp only [Pulse.kick,h i j,mul_sum,map_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem diagonal_binary {u : A → ℂ} (s : ∀ i, u i * conj (u i) = 1)
    {D : Table A} (d : Binary D) :
    Binary (Pulse.kick (fun x => conj (u x)) D) := by
  refine ⟨diagonal_positive _ d.yes,?_⟩
  have a : diagOne - Pulse.kick (fun x => conj (u x)) D =
      Pulse.kick (fun x => conj (u x)) (diagOne - D) := by
    funext x y
    by_cases e : x = y
    · subst y
      simp [diagOne,Pulse.kick,mul_comm (conj _) (u x),s]
    · simp [diagOne,Pulse.kick,e]
  rw [a]
  exact diagonal_positive _ d.no

variable [Fintype O] (T : Detector A O) (H K : A → ℝ) (t : ℝ)
variable (model : Question m → O → ℝ)

def good := univ.filter (fun v : Question m × O => wins difference model v.1 v.2)

def winEffect :=
  Pulse.kick (fun x => conj (gate H K t x)) ((report T m).event (good model))

theorem win_allowed : Binary (winEffect T H K t model) :=
  diagonal_binary (unit_modulus H K t) ((report T m).binary _)

theorem win_conserves {L : A → ℝ} (h : ∀ o, Invariant L (T.E o)) :
    Invariant (ignoreLabel L) (winEffect T H K t model) := by
  intro x y e
  simp only [winEffect,Pulse.kick,Detector.event,sum_apply,commutes T h _ _ _ e,sum_const_zero,
    mul_zero]

variable [Fintype A]

theorem win_weight (R : Table (Question m × A)) :
    (weight R (winEffect T H K t model)).re = pass model (trial T H K t R) := by
  have k : weight R (winEffect T H K t model) =
      weight (applyGate H K t R) ((report T m).event (good model)) := by
    simp only [weight,winEffect,applyGate,Pulse.kick,starRingEnd_self_apply]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [k,← Detector.coarse,good,sum_filter]
  rfl

theorem kept_weight (R : Table (Question m × A)) :
    (weight (kept R) (winEffect T H K t model)).re =
      successes model (result T H K t R) := by
  rw [win_weight,← two_tests]
  rfl
end Filter
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
