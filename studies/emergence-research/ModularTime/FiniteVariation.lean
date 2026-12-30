import ModularTime.FiniteCopies

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

def var_pass (N : ℕ) (z : ℂ) (g : ℕ → ℂ) :=
  ∀ i j k l, i ≤ N → j ≤ N → k ≤ N → l ≤ N → i+j = k+l →
  z^i * g j + g i * z^j = z^k * g l + g k * z^l

def vel (z : ℂ) (i : ℕ) := (i:ℂ)*z^(i-1)

theorem product {i j : ℕ} (z : ℂ) : z^i * vel z j + vel z i * z^j = vel z (i+j) := by
  have h (n : ℕ) : HasDerivAt (fun w : ℂ => w^n) (vel z n) z := by
    simpa [vel] using (hasDerivAt_id' z).pow n
  have v := (h i).mul (h j)
  rw [add_comm]
  simpa only [← pow_add] using v.unique (by simp only [Pi.mul_def,← pow_add]; exact h _)

theorem model (N : ℕ) (B C z : ℂ) :
    var_pass N z (fun i => B*z^i + C*vel z i) := by
  have a (i j : ℕ) :
      z^i*(B*z^j+C*vel z j) + (B*z^i+C*vel z i)*z^j =
        2*B*z^(i+j)+C*vel z (i+j) := by rw [pow_add,← product];ring
  intro i j k l _ _ _ _ h
  rw [a,a,h]

theorem variation (N : ℕ) (z : ℂ) (g : ℕ → ℂ) :
    var_pass N z g ↔ ∃ B C : ℂ, ∀ i ≤ N, g i = B*z^i + C*vel z i := by
  constructor
  · intro h
    let q := fun i => g 0*z^i + (g 1-g 0*z)*vel z i
    have s : q 0 = g 0 := by simp [q,vel]
    have t : q 1 = g 1 := by simp [q,vel]
    refine ⟨g 0,g 1-g 0*z,?_⟩
    intro i hi
    change g i = q i
    induction i with
    | zero => exact s.symm
    | succ i ih =>
      have m : var_pass N z q := model _ _ _ _
      have e := m 0 (i+1) i 1 (by omega) hi (by omega) (by omega) (by omega)
      have k := h 0 (i+1) i 1 (by omega) hi (by omega) (by omega) (by omega)
      rw [s,t,← ih (by omega),pow_zero,one_mul] at e
      rw [pow_zero,one_mul] at k
      exact add_right_cancel (k.trans e.symm)
  rintro ⟨B,C,h⟩ i j k l a b c d w
  rw [h i a,h j b,h k c,h l d]
  exact model N B C z i j k l a b c d w

end ModularTime.RayModel
end
