import WeightProjectionCount

/-! # Retaining integrated zero-weight labels

Count the active slots, leaving the other atoms fixed. At a fixed
configuration a polynomial identity becomes a polynomial in the common
active scale. Its admissible relations are stable under the Euler
operator and vanish at one, hence all their coefficients vanish.
-/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ Wheeler.Poly
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000

open Polynomial

/-- An Euler-stable class of polynomials vanishing at 1 is zero,
provided it is closed under subtracting an integer times the input
from its Euler derivative. -/
private theorem euler_elimination (P : ℝ[X] → Prop)
    (at_one : ∀ f, P f → f.eval 1 = 0)
    (step : ∀ f, P f → ∀ i : ℕ, P (X * derivative f - C (i:ℝ) * f))
    (f : ℝ[X]) (hf : P f) : f = 0 := by
  suffices ∀ (s : Finset ℕ) (g : ℝ[X]), P g → g.support ⊆ s → g = 0 from
    this _ f hf Finset.Subset.rfl
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun _ _ hs => support_eq_empty.mp (Finset.subset_empty.mp hs)
  | @insert i s _ ih =>
    intro g hg hs
    have coeff (j : ℕ) : (X * derivative g - C (i:ℝ) * g).coeff j =
        ((j:ℝ) - i) * g.coeff j := by
      rw [coeff_sub, coeff_C_mul, sub_mul]
      cases j with
      | zero => simp
      | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]
    have hz : X * derivative g - C (i:ℝ) * g = 0 := by
      refine ih _ (step g hg i) fun j hj => ?_
      rw [mem_support_iff, coeff] at hj
      obtain ⟨hn,hm⟩ := not_or.mp (mt mul_eq_zero.mpr hj)
      exact (Finset.mem_insert.mp (hs (mem_support_iff.mpr hm))).resolve_left
        (fun e => hn (by rw [e, sub_self]))
    have hm : g = monomial i (g.coeff i) := by
      ext j
      by_cases he : j = i
      · rw [he, coeff_monomial_same]
      rw [coeff_monomial_of_ne _ he]
      have hc := coeff j
      rw [hz, coeff_zero] at hc
      exact (mul_eq_zero.mp hc.symm).resolve_left
        (sub_ne_zero.mpr (by exact_mod_cast he))
    have he := at_one g hg
    rw [hm, eval_monomial, one_pow, mul_one] at he
    rw [hm, he, map_zero]

private def atomPath (z : Q) (a : L) : ℝ[X] := by
  classical
  exact if Active a then C (region.calculus.value z a) * X else C (region.calculus.value z a)

def activePath (z : Q) : Poly L → ℝ[X]
  | .lit r => C r
  | .atom a => atomPath z a
  | .add p q => activePath z p + activePath z q
  | .mul p q => activePath z p * activePath z q

theorem path_one (z : Q) (p : Poly L) :
    (activePath z p).eval 1 = ev (region.calculus.value z) p := by
  induction p with
  | atom a => rw [activePath, atomPath]; split <;> simp
  | lit | add | mul => simp_all [activePath]

theorem path_zero (z : Q) (p : Poly L) :
    (activePath z p).eval 0 = ev (projection z) p := by
  induction p with
  | atom a =>
    rw [activePath, ev_atom, atomPath, projection]
    split <;> simp
  | lit | add | mul => simp_all [activePath]

theorem path_counted (z : Q) (p : Poly L) :
    activePath z (Poly.delta counted p) = X * derivative (activePath z p) := by
  induction p with
  | lit a => simp [Poly.delta, activePath]
  | atom a =>
    rw [delta_atom, activePath, activePath]
    by_cases h : Active a
    · have hc : counted a = a := by simp only [counted, if_pos h]
      rw [hc, atomPath, if_pos h, derivative_C_mul_X, mul_comm]
    · have hz : atomPath z 0 = 0 := by
        unfold atomPath
        split <;> simp [zero_integral]
      rw [show counted a = 0 by simp only [counted, if_neg h], hz]
      simp [atomPath, h]
  | add p q hp hq => rw [delta_add, activePath, activePath, hp, hq, map_add, mul_add]
  | mul p q hp hq =>
    rw [delta_mul, activePath, activePath, activePath, activePath, hp, hq, derivative_mul]
    ring

theorem path_vanish {p : Poly L} (hp : Uses (fun a => ∃ c, Eigen a c) p)
    (h : ∀ z, ev (region.calculus.value z) p = 0) (z : Q) : activePath z p = 0 := by
  let P (f : ℝ[X]) := ∃ q : Poly L, Uses (fun a => ∃ c, Eigen a c) q ∧
    (∀ y, ev (region.calculus.value y) q = 0) ∧ activePath z q = f
  refine euler_elimination P ?_ ?_ _ ⟨p,hp,h,rfl⟩
  · rintro _ ⟨q,_,hq,rfl⟩
    rw [path_one, hq]
  · rintro _ ⟨q,gq,hq,rfl⟩ i
    refine ⟨.add (Poly.delta counted q) (.mul (.lit (-(i:ℝ))) q),
      ⟨counted_uses gq,trivial,gq⟩,?_,?_⟩
    · intro y
      simp only [ev_add, ev_mul, ev_lit, counted_preserves q gq hq, hq, mul_zero, add_zero]
    · simp only [activePath, path_counted, map_neg, neg_mul, sub_eq_add_neg]

theorem projection_vanish {p : Poly L} (hp : Uses (fun a => ∃ c, Eigen a c) p)
    (h : ∀ z, ev (region.calculus.value z) p = 0) (z : Q) : ev (projection z) p = 0 := by
  rw [← path_zero, path_vanish hp h, eval_zero]

theorem projection_eq {p q : Poly L}
    (hp : Uses (fun a => ∃ c, Eigen a c) p) (hq : Uses (fun a => ∃ c, Eigen a c) q)
    (h : ∀ z, ev (region.calculus.value z) p = ev (region.calculus.value z) q)
    (z : Q) : ev (projection z) p = ev (projection z) q := by
  have he := projection_vanish (p := .add p (.mul (.lit (-1)) q)) ⟨hp,trivial,hq⟩
    (by intro y; simp [h y]) z
  simpa [← sub_eq_add_neg, sub_eq_zero] using he

#print axioms path_one
#print axioms path_zero
#print axioms path_counted
#print axioms path_vanish
#print axioms projection_vanish
#print axioms projection_eq
end ADM.Quantum.Weight
