import Formal.ClockMixedReferenceLottery

/-!
Joint Born probabilities for the two mixed signal states. The same
formula covers a lottery with a single deterministic branch, and
also gives exactly the loss on the unpooled tickets.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.MixedReference
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {H P : Operator X} {K : Operator Y} {E : I → ℝ}
open Challenge Storage
variable {n : ℕ} {ε : ℝ}

def Uniform (M : Lottery H I) (P : Operator X) (ε : ℝ) :=
  ∀ ρ, State ρ → |M.reply ρ - probability P ρ| ≤ ε

theorem average (A : Plan H I) (v : J → X → ℂ) :
    BinaryStates.reply A (∑ j, ray (v j)) = ∑ j, A.yes (v j) := by
  have one (i : I) :
      BinaryStates.branch A (∑ j, ray (v j)) i = ∑ j, A.answer (v j) i := by
    letI := A.finite i
    change probability (induced (A.reader i)) _ = _
    simp only [sum_prob,prob_ray,BinaryStates.recover]
    rfl
  simp only [BinaryStates.reply,one,mul_sum,Plan.yes]
  rw [sum_comm]

theorem calibrated (A : Plan H I) (g : A.accurate P ε) : Uniform (allow A) P ε := by
  intro ρ b
  rw [allow_reply A b.positive]
  have z := b.normalized
  obtain ⟨v,rfl⟩ := ProgramPacking.rays b.positive
  have u : ∑ i, weight (v i) = 1 := by
    apply Complex.ofReal_injective
    simpa only [Matrix.trace_sum,trace_ray,Complex.ofReal_sum,Complex.ofReal_one] using z
  rw [average,sum_prob,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, ε * weight (v i) := by
      apply sum_le_sum
      intro i _
      rw [prob_ray]
      exact g _
    _ = ε := by rw [← mul_sum,u,mul_one]

variable (L : Fin n → Link H P) (M : Lottery H I)
def mistakes (w : Bool → ℝ) := risk w (pooled L) M.reply

theorem same (e : Exam L) (A : Plan H I)
    (h : ∀ ρ : Mat X, ρ.PosSemidef → M.reply ρ = BinaryStates.reply A ρ) (w : Bool → ℝ) :
    mistakes L M w = BinaryStates.loss L A w := by
  rw [mistakes,BinaryStates.loss,risk,risk,h _ (e.states false).positive,h _ (e.states true).positive]

theorem tickets (s : SymmetricOp H) (e : Exam L) :
    mistakes L M (prior L) = ∑ t, draw L t *
      (if t.2.2 then 1 - M.reply (ray (vector L t)) else M.reply (ray (vector L t))) := by
  obtain ⟨A,_,h⟩ := M.reduce s
  rw [same L M e A h]
  change BinaryStates.error L A = _
  rw [identical L e.distribution.pos,← A.scored]
  apply sum_congr rfl
  intro t _
  rw [h _ (ray_psd _),pure_input]
  rfl

end ClockNetwork.MixedReference
