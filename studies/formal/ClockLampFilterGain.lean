import Formal.ClockLampFilterDual

/-!
The diagonal certificate bounds the squared norm of the
output by a weighted sum of squared input errors. No
independence or distribution of errors is required.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

variable {I : Type} [Fintype I] {u v d : I → ℝ} {x y : ℝ}

theorem contraction (w : Certificate d u v) (e : I → ℝ) :
    (∑ i, u i * e i)^2 + (∑ i, v i * e i)^2 ≤ ∑ i, d i * (e i)^2 := by
  let x := ∑ i, u i * e i
  let y := ∑ i, v i * e i
  have p := sum_le_sum (s:=univ) (fun i _ => young (w.pos i) (x*u i+y*v i) (e i))
  have j : ∑ i, 2*(x*u i+y*v i)*e i = 2*(x^2+y^2) := by
    calc
      _ = 2*(x*(∑ i, u i*e i)+y*(∑ i, v i*e i)) := by
        simp only [mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [← show x = ∑ i, u i*e i from rfl,← show y = ∑ i, v i*e i from rfl];ring
  rw [j,sum_add_distrib] at p
  change x^2+y^2 ≤ _
  linarith only [p,dual w x y]

theorem bounded_noise {g δ : ℝ} (w : Certificate d u v)
    (c : ∑ i, d i ≤ g^2) (e : I → ℝ) (p : ∀ i, |e i| ≤ δ) :
    (∑ i, u i * e i)^2 + (∑ i, v i * e i)^2 ≤ (g*δ)^2 := by
  rw [mul_pow]
  apply (contraction w e).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right c (sq_nonneg δ))
  rw [sum_mul]
  refine sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (w.pos i).le)
  exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (p i) 2)

theorem read_bound {m : Fin 3} {d : Fin 14 → ℝ} {g δ : ℝ} (w : Certificate d
    (fun k => (coefficient m k).re) (fun k => (coefficient m k).im))
    (c : ∑ i, d i ≤ g^2) (e : Fin 14 → ℝ) (p : ∀ i, |e i| ≤ δ) (h : 0 ≤ g*δ) :
    ‖read m e‖ ≤ g*δ := by
  apply le_of_sq_le_sq _ h
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [read,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,← pow_two]
  exact bounded_noise w c e p

end ClockNetwork.LampFilter
