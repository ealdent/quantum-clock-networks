import Formal.ClockOffsetCenter

/-!
The minimum scalar-shifted norm and the largest coupling
at any given norm budget. The six-site cutoff depends
on which of these two resource definitions is used.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (φ ψ : Source d) (p : Top)
variable (h : weight φ = 1) (k : weight ψ = 1) (hd : 2 ≤ d)
include h k hd

theorem centered {a : ℝ} (ha : 0 ≤ a) :
    IsLeast (allowances (law A B φ ψ) a) (a*p.level / 2) := by
  have h₀ := ground A B φ ψ h k
  refine least_shift _ (symmetric A B φ ψ) (by linarith [p.low]) (positive A B φ ψ)
    (form_bound A B φ ψ p h k) ha ?_ (norm_exact A B φ ψ p h k hd).2
  exact ⟨_,by rw [h₀.1];exact zero_lt_one,(vanishes A B φ ψ _).mpr h₀.2⟩

variable (n r : ℕ) [NeZero n] [NeZero r] [Fact (2 < n)] (e : (n:ZMod r) ≠ 0)
variable (q : Profile)

def afforded (G : Operator X) (δ : ℝ) (P : Pair G δ) (φ ψ : Source d) (b : ℝ) :=
  ∃ a : ℝ, 0 ≤ a ∧ unique_target P φ ψ a ∧
    ∃ y ∈ allowances (law (left P d) (right P d) φ ψ) a, y ≤ b

theorem under_budget {b : ℝ} (hb : 0 ≤ b) :
    afforded _ _ (standing e) φ ψ b ↔ d ≤ capacity q (2*b/p.level) (spacing n) := by
  have w : 0 < p.level := by linarith [p.low]
  have c : 0 ≤ 2*b/p.level := by positivity
  rw [← room q _ _ d hd spacing_pos]
  constructor
  · rintro ⟨a,g,u,y,z,v⟩
    have t := (centered _ _ φ ψ p h k hd g).2 z
    exact lt_of_lt_of_le ((physical φ ψ a h k hd g q e).mp u)
      ((le_div_iff₀ w).mpr (by linarith only [t,v]))
  intro i
  refine ⟨_,c,(physical φ ψ _ h k hd c q e).mpr i,_,
    (centered _ _ φ ψ p h k hd c).1,?_⟩
  rw [div_mul_cancel₀ _ w.ne',mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end ClockNetwork.Offset
