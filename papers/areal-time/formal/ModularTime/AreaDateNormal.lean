import Mathlib.Analysis.InnerProductSpace.Basic
import ModularTime.AreaDateDifference

/-! Effect of a normal observation on the difference bound. Realify any
complex output spaces and retain the observation as part of the output vector. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open scoped InnerProductSpace

variable {E F I : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {w : I → ℕ → E} {u : ℕ → F} {n : ℕ} {q : ℝ}

structure Readout (w : I → ℕ → E) (u : ℕ → F) (n : ℕ) (q : ℝ) : Prop where
  initial : u 0 = 0
  final : u (n+1) = 0
  norm : ∀ i, ∑ j, ‖w j i‖^2 = ‖u i‖^2
  affinity : ∀ i ∈ range (n+1), ∑ j, ⟪w j (i+1),w j i⟫_ℝ = q * ⟪u (i+1),u i⟫_ℝ

theorem Readout.zero (h : Readout w u n q) {i : ℕ} (hi : u i = 0) (j : I) :
    w j i = 0 := by
  have ht := single_le_sum (f:=fun k => ‖w k i‖^2) (fun k _ => sq_nonneg _) (mem_univ j)
  rw [h.norm,hi,norm_zero,sq,zero_mul] at ht
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (w j i)])

theorem Readout.mass_eq (h : Readout w u n q) :
    (∑ j, mass n (w j)) = mass n u := by
  unfold mass
  rw [sum_comm]
  exact sum_congr rfl fun i _ => h.norm _

theorem Readout.distance (h : Readout w u n q) :
    (∑ j, difference n (w j)) = q*difference n u+2*(1-q)*mass n u := by
  have he (i : ℕ) (hi : i ∈ range (n+1)) :
      (∑ j, ‖w j (i+1)-w j i‖^2) =
       q*‖u (i+1)-u i‖^2+(1-q)*(‖u (i+1)‖^2+‖u i‖^2) := by
    simp only [norm_sub_sq_real,sum_sub_distrib,sum_add_distrib,← mul_sum]
    rw [h.norm,h.norm,h.affinity i hi]
    ring
  have h0 : (∑ i ∈ range (n+1), ‖u i‖^2) = mass n u := by
    rw [sum_range_succ']
    simp [mass,h.initial]
  have hn : (∑ i ∈ range (n+1), ‖u (i+1)‖^2) = mass n u := by
    rw [sum_range_succ]
    simp [mass,h.final]
  unfold difference
  rw [sum_comm,sum_congr rfl he,sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,h0,hn]
  ring

theorem normal_distance {d h m a : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) :
    let r := exp (-(d*h)^2/8)
    r*a + 2*(1-r)*m ≤ a + h^2*m*d^2/4 := by
  intro r
  have hr : r ≤ 1 := exp_le_one_iff.mpr (by have := sq_nonneg (d*h); linarith)
  have hl : 1-r ≤ (d*h)^2/8 := by
    dsimp [r]
    linarith only [Real.add_one_le_exp (-(d*h)^2/8)]
  linarith only [mul_le_mul_of_nonneg_right hr ha,mul_le_mul_of_nonneg_right hl hm]

theorem Readout.precision {d h s : ℝ} (hr : Readout w u n (exp (-(d*h)^2/8)))
    (y : I → ℝ) (hh : 0 < h) (hm : 0 < mass n u)
    (ha : difference n u ≤ h^2*mass n u*s^2) :
    1 ≤ (s^2+d^2/4)*(4*((∑ j, loss n h (y j) (w j))/mass n u)+h^2) := by
  have h1 := uncertainty y hh (hr.zero hr.initial) (hr.zero hr.final)
    (by rwa [hr.mass_eq])
  rw [hr.mass_eq,hr.distance] at h1
  have hd : 0 ≤ difference n u := sum_nonneg fun i _ => sq_nonneg _
  have hl : 0 ≤ ∑ j, loss n h (y j) (w j) :=
    sum_nonneg fun j _ => sum_nonneg fun i _ => by positivity
  have h2 := normal_distance (d:=d) (h:=h) hm.le hd
  have h3 := h1.trans (mul_le_mul_of_nonneg_right
    (h2.trans (add_le_add_right ha _)) (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < (h*mass n u)^2 by positivity)
  rw [mul_one]
  refine h3.trans_eq ?_
  field_simp

end ModularTime.Gowdy.HistoryReader.Date
