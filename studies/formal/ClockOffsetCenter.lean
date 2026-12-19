import Formal.ClockOffsetStrength

/-!
A scalar energy shift leaves every gap unchanged.
Minimize the interaction norm over these energy conventions
using the zero state and the alternating mode.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {D R : Type} [Fintype D] [Fintype R]

variable (K : Operator D)
def shift (a c : ℝ) := (a:ℂ) • K - (c:ℂ) • (LinearMap.id : Operator D)

theorem endpoints {L a b c : ℝ} (u : D → ℂ) (h : 0 < weight u)
    (e : Eigen K L u) (r : 0 ≤ b) (z : Witness.BoundedBy (shift K a c) (b^2)) :
    -b ≤ a*L-c ∧ a*L-c ≤ b := by
  have w := z u
  have f : shift K a c u = ((a*L-c:ℝ):ℂ) • u := by
    rw [shift,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      LinearMap.id_apply,Complex.ofReal_sub,Complex.ofReal_mul,sub_smul,
      show K u = _ from e,smul_smul]
  rw [f,smul_mass,Complex.normSq_ofReal,← sq] at w
  have j := le_of_mul_le_mul_right w h
  exact abs_le.mp (by nlinarith [sq_abs (a*L-c)])

theorem half {L a : ℝ} (s : SymmetricOp K) (h : 0 < L) (p : ∀ x, 0 ≤ (dot x (K x)).re)
    (b : ∀ x, (dot x (K x)).re ≤ L * weight x) :
    Witness.BoundedBy (shift K a (a*L/2)) ((a*L/2)^2) := by
  intro x
  have r : shift K a (a*L/2) x = (a:ℂ) • (K x-((L/2:ℝ):ℂ) • x) := by
    rw [shift,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      LinearMap.id_apply,smul_sub,smul_smul,mul_div_assoc,Complex.ofReal_mul]
  rw [r,smul_mass,Complex.normSq_ofReal,shifted_weight K (L/2) s x]
  linarith only [mul_le_mul_of_nonneg_left (bounded_square K L s h p b x) (sq_nonneg a)]

def allowances (a : ℝ) := {b : ℝ | 0 ≤ b ∧ ∃ c, Witness.BoundedBy (shift K a c) (b^2)}

theorem least_shift {L a : ℝ} (s : SymmetricOp K) (h : 0 < L) (p : ∀ x, 0 ≤ (dot x (K x)).re)
    (b : ∀ x, (dot x (K x)).re ≤ L * weight x) (ha : 0 ≤ a)
    (lo : ∃ u, 0 < weight u ∧ Eigen K 0 u) (hi : ∃ v, 0 < weight v ∧ Eigen K L v) :
    IsLeast (allowances K a) (a*L/2) := by
  obtain ⟨u,f,e⟩ := lo
  obtain ⟨v,g,j⟩ := hi
  refine ⟨⟨by positivity,a*L/2,half K s h p b⟩,?_⟩
  rintro z ⟨r,c,w⟩
  linarith only [(endpoints K u f e r w).1,(endpoints K v g j r w).2]

end ClockNetwork.Offset
