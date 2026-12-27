import Formal.ClockDurations

/-!
Trace out position, token and every site record. A family of readings
may determine the conditional spin up to phase. Keep the probability
factor to avoid conditioning on a null event.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open scoped ComplexConjugate

variable {A D B : Type} [Fintype A] [Fintype D]
variable (l : Gate A) (r : Gate D) (f : Policy (graph n) B)
variable [Fintype B] (w : Spin A D)

def reduce (u : Base n B → Spin A D) (P : ℕ → ℕ → ℝ) (s t : A × D) :=
  ∑ z, (P (reading z true) (reading z false) : ℂ) * u z s * conj (u z t)

def chance (u : Base n B → Spin A D) (P : ℕ → ℕ → ℝ) :=
  expectation u (fun z => P (reading z true) (reading z false))

theorem conditional (hw : weight w = 1) (P : ℕ → ℕ → ℝ) (v : Spin A D)
    (h : ∀ a b, P a b ≠ 0 → ∃ c : ℂ, Complex.normSq c = 1 ∧
      ∀ s, evolve l r a b w s = c * v s) (s t : A × D) :
    reduce (state l r f w) P s t =
      (chance (state l r f w) P : ℂ) * v s * conj (v t) := by
  simp only [reduce,chance,expectation,Complex.ofReal_sum,sum_mul,Complex.ofReal_mul]
  refine sum_congr rfl fun z _ => ?_
  by_cases e : ValidAt f z
  · by_cases q : P (reading z true) (reading z false) = 0
    · simp [q]
    obtain ⟨c,unit,a⟩ := h _ _ q
    rw [uniform _ _ _ _ hw _ e,at_valid _ _ _ _ _ e,at_valid _ _ _ _ _ e,
      a,a,map_mul,map_mul,← level_sq,← Complex.mul_conj]
    have d : c * conj c = 1 := by rw [Complex.mul_conj,unit,Complex.ofReal_one]
    linear_combination
      (↑(P (reading z true) (reading z false)) * level f * conj (level f) * v s * conj (v t)) * d
  rw [invalid _ _ _ _ _ e]
  simp [weight]

theorem joint_spin (hw : weight w = 1) (a b : ℕ) (p : a+b+2 ≤ n) (s t : A × D) :
    reduce (state l r f w) (two a b) s t =
      ((if a = 0 ∧ b = 0 then 1 else 0)+1 : ℂ) / (Circle.multiplicity n : ℂ) *
        evolve l r a b w s * conj (evolve l r a b w t) := by
  have k (u v : ℕ) (h : two a b u v ≠ 0) : ∃ c : ℂ, Complex.normSq c = 1 ∧
      ∀ i, evolve l r u v w i = c * evolve l r a b w i := by
    obtain ⟨rfl,rfl⟩ : u = a ∧ v = b := by by_contra d; simp [two,d] at h
    exact ⟨1,Complex.normSq_one,fun _ => (one_mul _).symm⟩
  rw [conditional _ _ _ _ hw _ _ k,chance,joint _ _ _ _ hw a b p]
  split_ifs <;> simp

end ClockNetwork.Hands
