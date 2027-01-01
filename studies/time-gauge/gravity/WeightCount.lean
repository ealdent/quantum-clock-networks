import WeightCountUses
import Mathlib.Algebra.Polynomial.Derivative

/-! # Degree counting preserves polynomial relations exactly under dilation

The auxiliary indeterminate scales every atom at once.  On its degree-j
coefficient, the derivation extending the identity on atoms acts by j.
Removing one weight at a time therefore reduces any relation to a
monomial, whose value at one already determines it.
-/
noncomputable section
namespace Wheeler.Poly
open Polynomial

variable {L Q : Type}

/-- Restriction of a polynomial expression to the line through an assignment. -/
def ray (x : L → ℝ) : Poly L → ℝ[X]
  | lit a => C a
  | atom a => C (x a) * X
  | add p q => ray x p + ray x q
  | mul p q => ray x p * ray x q

theorem ray_eval (x : L → ℝ) (p : Poly L) (c : ℝ) :
    (ray x p).eval c = ev (fun a => c * x a) p := by
  induction p <;> simp [ray, *]
  exact mul_comm _ _

theorem ray_delta (x : L → ℝ) (p : Poly L) :
    ray x (delta id p) = X * derivative (ray x p) := by
  induction p with
  | lit a => simp [delta,ray]
  | atom a => rw [delta_atom,id_eq,ray,derivative_C_mul_X,mul_comm]
  | add p q hp hq => rw [delta_add,ray,ray,hp,hq,map_add,mul_add]
  | mul p q hp hq =>
    rw [delta_mul,ray,ray,ray,ray,hp,hq,derivative_mul]
    ring

theorem ray_delta_coeff (x : L → ℝ) (p : Poly L) (j : ℕ) :
    (ray x (delta id p)).coeff j = (j : ℝ) * (ray x p).coeff j := by
  rw [ray_delta]
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

variable {G : L → Prop} {v : Q → L → ℝ}

section
variable (h : ∀ p : Poly L, Uses G p → (∀ z, ev (v z) p = 0) → ∀ z, ev (v z) (delta id p) = 0)

include h

/-- At each evaluation, every homogeneous component of a relation vanishes.
The induction keeps a relation at all configurations, while counting its
remaining degrees only at the chosen configuration. -/
theorem zero_ray (p : Poly L) (hg : Uses G p) (hp : ∀ z, ev (v z) p = 0)
    (z : Q) : ray (v z) p = 0 := by
  suffices ∀ (s : Finset ℕ) (q : Poly L), Uses G q → (∀ y, ev (v y) q = 0) →
      (ray (v z) q).support ⊆ s → ray (v z) q = 0 from this _ p hg hp Finset.Subset.rfl
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro q _ _ hq
    exact support_eq_empty.mp (Finset.subset_empty.mp hq)
  | @insert i s _ ih =>
    intro q gq hq hs
    let r := add (delta id q) (mul (lit (-(i:ℝ))) q)
    have gr : Uses G r := ⟨gq.delta_id, trivial, gq⟩
    have hr (y : Q) : ev (v y) r = 0 := by simp [r,h q gq hq y,hq y]
    have coeff (j : ℕ) : (ray (v z) r).coeff j =
        ((j:ℝ) - i) * (ray (v z) q).coeff j := by
      simp only [r,ray,coeff_add,ray_delta_coeff,coeff_C_mul]
      ring
    have er : ray (v z) r = 0 := by
      refine ih r gr hr fun j hj => ?_
      rw [mem_support_iff,coeff] at hj
      obtain ⟨hji,hj'⟩ := not_or.mp (mt mul_eq_zero.mpr hj)
      exact (Finset.mem_insert.mp (hs (mem_support_iff.mpr hj'))).resolve_left
        (fun e => hji (by rw [e,sub_self]))
    have em : ray (v z) q = monomial i ((ray (v z) q).coeff i) := by
      ext j
      by_cases hj : j = i
      · rw [hj,coeff_monomial_same]
      rw [coeff_monomial_of_ne _ hj]
      have e := coeff j
      rw [er,coeff_zero] at e
      exact (mul_eq_zero.mp e.symm).resolve_left
        (sub_ne_zero.mpr (by exact_mod_cast hj))
    have e : (ray (v z) q).eval 1 = 0 := by simpa [ray_eval] using hq z
    rw [em,eval_monomial,one_pow,mul_one] at e
    rw [em,e,map_zero]

theorem zero_scaled (p : Poly L) (hg : Uses G p) (hp : ∀ z, ev (v z) p = 0)
    (z : Q) (c : ℝ) : ev (fun a => c * v z a) p = 0 := by
  rw [← ray_eval,zero_ray h p hg hp z,eval_zero]

end

theorem zero_at_origin [Nonempty Q]
    (h : ∀ p : Poly L, Uses G p → (∀ z, ev (v z) p = 0) → ∀ z, ev (v z) (delta id p) = 0)
    (p : Poly L) (hg : Uses G p)
    (hp : ∀ z, ev (v z) p = 0) : ev (fun _ => 0) p = 0 := by
  obtain ⟨z⟩ := ‹Nonempty Q›
  simpa using zero_scaled h p hg hp z 0

#print axioms ray_eval
#print axioms ray_delta
#print axioms ray_delta_coeff
#print axioms zero_ray
#print axioms zero_scaled
#print axioms zero_at_origin
end Wheeler.Poly
