import Formal.ClockModeAction

/-!
Separation of variables on the full physical operator. A cyclic
wave of cost r yields the ordinary Laplacian on the legal shapes
with a diagonal r only at the blank shape.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

def pattern (v : Wall.Index n q → ℂ) (u : Shape n → ℝ) : Point n q → ℂ :=
  fun p => v p.1 * (u p.2:ℂ)

variable (v : Wall.Index n q → ℂ) (u : Shape n → ℝ)

omit [NeZero q] in
theorem sliding {r : ℝ} (c : ∀ i, cycle v i = (r:ℂ)*v i)
    (i : Wall.Index n q) (a : Shape n) :
    slidePart (pattern v u) i a = v i * (pin r a * u a:ℝ) := by
  by_cases h : a = start n
  · have k := c i
    unfold cycle at k
    simp only [slidePart,if_pos h,cycle,pattern,pin,Complex.ofReal_mul]
    linear_combination (u a : ℂ)*k
  simp [slidePart,pin,h]

omit [NeZero q] in
theorem working (i : Wall.Index n q) (a : Shape n) :
    localPart (pattern v u) i a =
      v i * (↑(∑ b, if move a b then u a - u b else 0) : ℂ) := by
  simp only [localPart,pattern,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  split <;> simp [mul_sub]

variable (e : (n:ZMod q) ≠ 0)
include e

theorem eigen {r d : ℝ} (c : ∀ i, cycle v i = (r:ℂ)*v i)
    (l : ∀ a, action r u a = d*u a) :
    H (pack (pattern v u)) = (1+(d:ℂ)) • pack (pattern v u) := by
  funext x
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases h : Wall.Legal (rule n) x
  · obtain ⟨⟨i,a⟩,rfl⟩ := locate e h
    rw [operate _ e,working,sliding v u c,locate_value e]
    have k : (↑(action r u a) : ℂ) = d*(u a:ℂ) := by rw [l,Complex.ofReal_mul]
    rw [action,Complex.ofReal_add] at k
    change v i * (u a : ℂ) + _ = (1 + (d:ℂ)) * (v i * (u a:ℂ))
    linear_combination v i * k
  rw [vanishing _ e h,outside e _ h,mul_zero]

theorem normalized (c : weight v = 1) (l : ∑ a, (u a)^2 = 1) :
    weight (pack (pattern v u)) = 1 := by
  rw [weight,sum_legal e]
  · simp only [locate_value e,pattern,map_mul,Complex.normSq_ofReal,← sq,← mul_sum,l,mul_one]
    exact c
  intro x k
  rw [outside e _ k,map_zero]

theorem excited {r : ℝ} (c : ∀ i, cycle v i = (r:ℂ)*v i) (m : weight v = 1) :
    let u := pack (pattern v (profile n r))
    H u = (1+(rate n r:ℂ)) • u ∧ weight u = 1 :=
  ⟨eigen _ _ e c (profile_eq r),normalized _ _ e m (unit r)⟩

end ClockNetwork.Resonance
