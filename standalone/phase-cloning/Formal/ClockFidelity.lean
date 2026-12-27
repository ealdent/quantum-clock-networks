import Formal.ClockNoSignal

/-!
A two-outcome estimate in the same finite complex product basis.
Squared probability error plus fidelity is at most one. No measurement
is made on the source or on a heralding flag before scoring the event.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {X : Type} [Fintype X]

namespace Readout
open scoped ComplexConjugate
open Intervention

def dot (g u : X → ℂ) := ∑ x, conj (g x) * u x

theorem dot_self (g : X → ℂ) : dot g g = (weight g:ℂ) := by
  simp only [dot,weight,Complex.ofReal_sum,← Complex.mul_conj]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem difference (u g : X → ℂ) (a : ℂ) :
    weight (fun x => u x - a * g x) =
      weight u + Complex.normSq a * weight g - 2 * (conj a * dot g u).re := by
  have e (x : X) : u x * conj (a * g x) = conj a * (conj (g x) * u x) := by
    rw [map_mul]; ring
  simp only [weight,Complex.normSq_sub,Complex.normSq_mul,e,
    sum_sub_distrib,sum_add_distrib,← mul_sum,← Complex.re_sum,dot]

theorem cauchy (g u : X → ℂ) : Complex.normSq (dot g u) ≤ weight g * weight u := by
  have nn (v : X → ℂ) : 0 ≤ weight v := sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rcases (nn g).eq_or_lt with e|p
  · have z (x : X) : g x = 0 := Complex.normSq_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp e.symm x (mem_univ x))
    simp [dot,z,← e]
  have h := nn (fun x => u x - (dot g u / (weight g:ℂ)) * g x)
  rw [difference,Complex.normSq_div,Complex.normSq_ofReal,map_div₀,Complex.conj_ofReal,
    div_mul_eq_mul_div (conj (dot g u)),mul_comm (conj (dot g u)),Complex.mul_conj,
    ← Complex.ofReal_div,Complex.ofReal_re] at h
  field_simp at h
  linarith

theorem partition (P : X → Prop) (g u : X → ℂ) :
    dot g u = dot (blockOf P g) (blockOf P u) + dot (blockOf (fun x => ¬P x) g)
      (blockOf (fun x => ¬P x) u) := by
  simp only [dot,← sum_add_distrib]
  apply sum_congr rfl; intro x _
  by_cases v : P x <;> simp [blockOf,v]

theorem total (P : X → Prop) (u : X → ℂ) :
    weight (blockOf P u) + weight (blockOf (fun x => ¬P x) u) = weight u := by
  rw [← projected,← projected,hit,hit,weight,← sum_add_distrib]
  apply sum_congr rfl; intro x _
  by_cases v : P x <;> simp [v]

omit [Fintype X] in
theorem scalar (p q : ℝ) (a b : ℂ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (up : p ≤ 1) (uq : q ≤ 1) (s : Complex.normSq a ≤ p*q)
    (t : Complex.normSq b ≤ (1-p)*(1-q)) :
    (p-q)^2 + Complex.normSq (a+b) ≤ 1 := by
  rw [← Complex.sq_norm] at s t ⊢
  have f : (2 * ‖a‖ * ‖b‖)^2 ≤ (p * (1-p) + q * (1-q))^2 := by
    have h := mul_le_mul s t (sq_nonneg _) (mul_nonneg hp hq)
    nlinarith [sq_nonneg (p*(1-p)-q*(1-q))]
  have d := le_of_sq_le_sq f (add_nonneg (mul_nonneg hp (sub_nonneg.mpr up))
    (mul_nonneg hq (sub_nonneg.mpr uq)))
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2]

theorem test (P : X → Prop) {g u : X → ℂ} (hg : weight g = 1) (hu : weight u = 1) :
    (hit P g - hit P u)^2 + Complex.normSq (dot g u) ≤ 1 := by
  rw [projected,projected,partition P]
  let Q (x : X) := ¬P x
  have nn (v : X → ℂ) : 0 ≤ weight v := sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have e : weight (blockOf Q g) = 1-weight (blockOf P g) :=
    eq_sub_of_add_eq' ((total P g).trans hg)
  have k : weight (blockOf Q u) = 1-weight (blockOf P u) :=
    eq_sub_of_add_eq' ((total P u).trans hu)
  refine scalar _ _ _ _ (nn _) (nn _) ?_ ?_ (cauchy ..) ?_
  · linarith [nn (blockOf Q g)]
  · linarith [nn (blockOf Q u)]
  rw [← e,← k]; exact cauchy ..

end Readout

end ClockNetwork
