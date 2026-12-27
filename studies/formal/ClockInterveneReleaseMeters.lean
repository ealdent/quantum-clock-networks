import Formal.ClockInterveneAddress

/-! Realize a mixed meter state by an energy-conserving isometry on the retained system alone. The unused energy goes into a finite environment. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Bridge
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
namespace Encoding
variable {H : A → ℝ} {E : M → ℝ} (c : Encoding H E) (F : B → ℝ)

def remaining (x : c.Env F × D) := x.1.val.1
def release (w : B → D → ℂ) : Send M B (c.Env F × D) :=
  fun x b y => if y.1 = c.out F x b then w b y.2 else 0

theorem conserves (w : B → D → ℂ) : Conserves E F (c.remaining F) (c.release F w) := by
  intro x b y h
  by_cases e : y.1 = c.out F x b
  · simp only [remaining,e,out,stamp]
    ring
  exact (h (if_neg e)).elim

variable [Fintype B] [Fintype M] [Fintype D]
variable {w : B → D → ℂ} {τ : Table B}

theorem contract (p : ∀ i j, τ i j = ∑ k, w i k * conj (w j k))
    (x y : M) (a b : B) :
    (∑ r, c.release F w x a r * conj (c.release F w y b r)) =
      if c.out F x a = c.out F y b then τ a b else 0 := by
  rw [Fintype.sum_prod_type,sum_eq_single (c.out F x a)]
  · by_cases h : c.out F x a = c.out F y b <;> simp [release,h,p]
  · intro i _ e
    simp [release,e]
  simp

theorem iso (s : State τ) (p : ∀ i j, τ i j = ∑ k, w i k * conj (w j k)) :
    Isometry (c.release F w) := by
  intro x y
  by_cases e : x = y
  · subst y
    simp only [c.contract F p,diagOne,if_true]
    exact s.one
  simp [c.contract F p,c.distinct,e,diagOne]

theorem joint (p : ∀ i j, τ i j = ∑ k, w i k * conj (w j k)) (ρ : Table A) :
    emit (c.start ρ) (c.release F w) = cut (sumLaw H F) (tensor ρ τ) := by
  funext x y
  rw [emit,sum_eq_single (c.atLevel x.1)]
  · rw [sum_eq_single (c.atLevel y.1)]
    · simp only [c.contract F p,c.surviving,start,and_self,if_true,cut,sumLaw,
        tensor,withProgram,mul_ite,mul_zero]
    · intro j _ e
      simp [start,e]
    simp
  · intro i _ e
    simp [start,e]
  simp

omit [Fintype D] in
theorem delivery (s : State τ) :
    ∃ (U : Type) (_ : Fintype U) (V : Send M B U) (G : U → ℝ),
      Isometry V ∧ Conserves E F G V ∧
      ∀ ρ, emit (c.start ρ) V = cut (sumLaw H F) (tensor ρ τ) := by
  obtain ⟨U,i,f,p⟩ := s.gram
  exact ⟨_,inferInstance,_,_,c.iso F s p,c.conserves F f,c.joint F p⟩

end Encoding
end Bridge
end Decision

end ClockNetwork.Intervene.Visibility
