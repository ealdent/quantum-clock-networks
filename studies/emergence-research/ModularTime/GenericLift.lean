import ModularTime.Unwrap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A pair of incommensurate transitions gives the unwrapping
certificate for almost every choice of three dates. -/
namespace ModularTime.Unwrap
open MeasureTheory Set Filter
noncomputable section
variable {n : ℕ} {F G : ℝ}

def independent (F G : ℝ) := ∀ a b : ℤ, a*F+b*G = 0 → a = 0 ∧ b = 0

theorem cut (o p q : Fin n) (op : o ≠ p) (oq : o ≠ q) (pq : p ≠ q)
    (A B C : ℝ) (nz : ¬ (A = 0 ∧ B = 0)) :
    ∀ᵐ T : Fin n → ℝ, A*(T p-T o)+B*(T q-T o) ≠ C := by
  let L : (Fin n → ℝ) → ℝ := fun T => A*(T p-T o)+B*(T q-T o)
  let S : AffineSubspace ℝ (Fin n → ℝ) :=
    ⟨{T | L T = C},by
      intro r u v w hu hv hw
      change L u = C at hu
      change L v = C at hv
      change L w = C at hw
      change L (r • (u - v) + w) = C
      simp only [L,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at *
      linear_combination r*hu-r*hv+hw⟩
  have pr : S ≠ ⊤ := by
    intro k
    have all (T : Fin n → ℝ) : L T = C := by
      change T ∈ S
      rw [k]
      exact AffineSubspace.mem_top _ _ _
    have a := all 0
    have b := all (fun i => if i = p then 1 else 0)
    have c := all (fun i => if i = q then 1 else 0)
    simp [L,op,oq,pq,pq.symm] at a b c
    exact nz ⟨b.trans a.symm,c.trans a.symm⟩
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_affineSubspace volume S pr

theorem generic (ind : independent F G)
    (o p q : Fin n) (op : o ≠ p) (oq : o ≠ q) (pq : p ≠ q) :
    ∀ᵐ T : Fin n → ℝ,
      free (F*(T p-T o)) (F*(T q-T o)) (G*(T p-T o)) (G*(T q-T o)) := by
  unfold free
  simp only [ae_all_iff]
  intro a b c d k
  by_cases h : a*F+c*G = 0 ∧ b*F+d*G = 0
  · obtain ⟨x,z⟩ := ind _ _ h.1
    obtain ⟨y,w⟩ := ind _ _ h.2
    exact Eventually.of_forall fun _ _ => ⟨x,y,z,w⟩
  filter_upwards [cut o p q op oq pq _ _ k h] with T t x
  exact (t (by linarith)).elim

end
end ModularTime.Unwrap
