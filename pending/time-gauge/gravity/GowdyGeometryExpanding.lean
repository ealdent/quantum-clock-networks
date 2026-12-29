import GowdyGeometryHomogeneous

/-!
# Curvature of the exceptional solutions

Only the time direction and one Killing direction participate in the
connection. Its coordinate coefficients are nonzero although every
component of the Riemann tensor vanishes on t > 0.
-/

noncomputable section
namespace ADM.Gowdy
open Finset
set_option maxHeartbeats 1500000

def Flat (φ γ : Field) : Prop :=
  ∀ p : ℝ × ℝ, 0 < p.1 → ∀ i j k l, Riem φ γ i j k l p = 0

/-- u is the single expanding spatial direction. -/
def expanding (u : Four) (B : ℝ) : Connection4 := fun i j k =>
  if i = 0 ∧ j = u ∧ k = u then fun p => B * p.1
  else if i = u ∧ ((j = 0 ∧ k = u) ∨ (j = u ∧ k = 0)) then fun p => 1/p.1
  else 0

private theorem expanding_deriv (u : Four) (B : ℝ) (p : ℝ × ℝ) (hp : 0 < p.1)
    (i j k l : Four) :
    partialD l (expanding u B i j k) p =
      if l = 0 then
        if i = 0 ∧ j = u ∧ k = u then B
        else if i = u ∧ ((j = 0 ∧ k = u) ∨ (j = u ∧ k = 0)) then -(1/p.1^2)
        else 0
      else 0 := by
  have h₁ : dt (fun q => B * q.1) p = B :=
    ((hasDerivAt_id' p.1).const_mul B).deriv.trans (mul_one B)
  have h₂ : dt (fun q => 1/q.1) p = -(1/p.1^2) := by
    refine (((hasDerivAt_const p.1 (1:ℝ)).div (hasDerivAt_id' p.1) hp.ne').deriv).trans ?_
    ring
  have h₃ : dx (fun q => B * q.1) p = 0 := (hasDerivAt_const p.2 (B * p.1)).deriv
  have h₄ : dx (fun q => 1/q.1) p = 0 := (hasDerivAt_const p.2 (1 / p.1)).deriv
  unfold expanding
  split_ifs <;> fin_cases l <;> simp_all [partialD]

theorem expanding_flat {u : Four} (hu : u ≠ 0) (B : ℝ) (p : ℝ × ℝ) (hp : 0 < p.1)
    (i j k l : Four) : riemann (expanding u B) i j k l p = 0 := by
  rw [riemann, expanding_deriv u B p hp, expanding_deriv u B p hp,
    ← sum_subset (subset_univ ({0,u} : Finset Four)) (by
      intro m _ hm
      simp only [mem_insert, mem_singleton, not_or] at hm
      simp [expanding, hm.1, hm.2])]
  rw [sum_insert (by simpa using Ne.symm hu : (0 : Four) ∉ ({u} : Finset Four)), sum_singleton]
  by_cases hi : i = 0 ∨ i = u
  case neg => push_neg at hi; simp [expanding, hi.1, hi.2]
  by_cases hj : j = 0 ∨ j = u
  case neg => push_neg at hj; simp [expanding, hj.1, hj.2]
  by_cases hk : k = 0 ∨ k = u
  case neg => push_neg at hk; simp [expanding, hk.1, hk.2]
  by_cases hl : l = 0 ∨ l = u
  case neg => push_neg at hl; simp [expanding, hl.1, hl.2]
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;>
    simp [expanding, hu, Ne.symm hu] <;> field_simp <;> ring

#print axioms expanding_flat

end ADM.Gowdy
