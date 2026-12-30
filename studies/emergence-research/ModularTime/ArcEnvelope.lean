import ModularTime.ArcWall

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Arc
variable (P : Arc) {x y z : ℝ}

def A := P.R * cos P.φ
def B := P.R * sin P.φ
def slack (x : ℝ) := 2*P.T*x-x^2-P.A+P.A*cos x+P.B*sin x

theorem Apos : 0 < P.A := mul_pos P.radius P.cpositive
theorem root : P.d^2+P.R*(cos P.θ+cos P.φ) = P.T^2 := by
  have h := P.tip
  rw [wall,show P.T-P.a= P.φ+π by unfold T;ring,cos_add_pi] at h
  linarith

theorem flip (y : ℝ) : cos (|y|-P.a) = cos (y-P.a) := by
  simp only [cos_sub,cos_abs,P.along,mul_zero,add_zero]

theorem centered (x : ℝ) : P.slack x = P.wall |P.T-x| := by
  rw [wall,P.flip,sq_abs,show P.T-x-P.a = (P.φ-x)+π by unfold T;ring,cos_add_pi,
    cos_sub,slack,A,B]
  linarith [P.root]

theorem nonnegative (a : 0 ≤ x) (b : x ≤ 2*P.T) : 0 ≤ P.slack x := by
  rw [P.centered]
  exact (P.results (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)).1

theorem equality (a : 0 ≤ x) (b : x ≤ 2*P.T) :
    P.slack x = 0 ↔ x = 0 ∨ x = P.T-P.d ∨ x = P.T+P.d ∨ x = 2*P.T := by
  rw [P.centered,(P.results (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)).2]
  have k := P.dpos
  have j := P.Tpos
  constructor
  · intro h
    rcases le_total 0 (P.T-x) with v|v
    · rw [abs_of_nonneg v] at h
      exact h.elim (fun _ => Or.inr (Or.inl (by linarith))) (fun _ => Or.inl (by linarith))
    rw [abs_of_nonpos v] at h
    exact h.elim (fun _ => Or.inr (Or.inr (Or.inl (by linarith))))
      (fun _ => Or.inr (Or.inr (Or.inr (by linarith))))
  rintro (rfl|rfl|rfl|rfl)
  · exact Or.inr (by rw [sub_zero,abs_of_pos j])
  · exact Or.inl (by rw [sub_sub_cancel,abs_of_pos k])
  · left
    rw [show P.T-(P.T+P.d) = -P.d by ring,abs_neg,abs_of_pos k]
  · right
    rw [show P.T-2*P.T = -P.T by ring,abs_neg,abs_of_pos j]

end Arc

end Bandwidth

end ModularTime.Krylov
end
