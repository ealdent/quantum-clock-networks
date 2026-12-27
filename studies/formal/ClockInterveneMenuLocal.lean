import Formal.ClockInterveneEntryGap

/-! Finite conserving questions. One sign probe for each ordered pair of local indices with equal energies. Reversing the order selects the perpendicular quadrature at no extra cost. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
def phase : ℂ := scale * (1 + I)

theorem phase_unit : ‖phase‖ = 1 := by
  have e : phase * conj phase = 1 := by
    simp only [phase,map_mul,scale_real,map_add,map_one,conj_I]
    rw [mul_mul_mul_comm,scale_sq]
    linear_combination (norm := ring) (-1/2:ℂ) * I_sq
  have h := congrArg norm e
  rw [norm_mul,norm_conj,norm_one] at h
  nlinarith [norm_nonneg phase]

theorem phase_sq : phase * phase = I := by
  rw [phase,mul_mul_mul_comm,scale_sq]
  linear_combination (norm := ring) (1/2:ℂ) * I_sq

abbrev Button (H : A → ℝ) := {p : A × A // H p.1 = H p.2}
variable {H : A → ℝ}

def ask (p : Button H) : Table A :=
  if p.val.1 = p.val.2 then diagAt p.val.1 else probe p.val.1 p.val.2 phase

variable [Fintype A]

theorem available (p : Button H) : Available H (ask p) := by
  unfold ask
  split
  · exact single_available _ _
  · exact probe_available p.property (by assumption) phase_unit

theorem recover (R : Table A) (i j : A) :
    phase * weight R (probe j i phase) - conj phase * weight R (probe i j phase) =
      2*I * R i j := by
  rw [probe_sum,probe_sum]
  have h : conj phase * conj phase = -I := by rw [← map_mul,phase_sq,conj_I]
  linear_combination (norm := ring) R i j * phase_sq - R i j * h

theorem one {R S : Table A} {ε : ℝ}
    (h : ∀ p : Button H, ‖weight R (ask p) - weight S (ask p)‖ ≤ ε)
    (i j : A) (e : H i = H j) : ‖R i j - S i j‖ ≤ ε := by
  by_cases k : i = j
  · subst j
    simpa [ask,spot_sum] using h ⟨(i,i),rfl⟩
  have r (p q : A) (g : H p = H q) (d : p ≠ q) :
      ‖weight R (probe p q phase) - weight S (probe p q phase)‖ ≤ ε := by
    simpa [ask,d] using h ⟨(p,q),g⟩
  have u : 2*I*(R i j - S i j) =
      phase*(weight R (probe j i phase) - weight S (probe j i phase)) -
      conj phase*(weight R (probe i j phase) - weight S (probe i j phase)) := by
    linear_combination (norm := ring) recover S i j - recover R i j
  have t := norm_sub_le (phase*(weight R (probe j i phase) - weight S (probe j i phase)))
    (conj phase*(weight R (probe i j phase) - weight S (probe i j phase)))
  rw [← u,norm_mul,norm_mul,norm_ofNat,norm_I,mul_one,norm_mul,phase_unit,one_mul,
    norm_mul,norm_conj,phase_unit,one_mul] at t
  linarith [r i j e k,r j i e.symm (Ne.symm k)]
end Menu

end ClockNetwork.Intervene.Visibility
