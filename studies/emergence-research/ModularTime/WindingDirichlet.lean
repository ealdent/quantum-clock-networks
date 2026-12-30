import ModularTime.WindingUpper
import Mathlib.NumberTheory.DiophantineApproximation.Basic

noncomputable section
namespace ModularTime.Windings
open Real

/-- Simultaneous approximation on all six measured edges. -/
theorem quarticUpper {t B : ℝ} (pt : 0 ≤ t) (ht : t ≤ 1/4) (hB : 4 ≤ B) :
    ∃ (q : ℤ) (F v d : ℝ), 1 ≤ (q:ℝ) ∧ 0 < F-4*q ∧ F+4*q ≤ 4*B ∧
      0 ≤ v ∧ v ≤ 1/4 ∧ 0 ≤ d ∧ d ≤ 1/4 ∧
      closeSix (atoms F q) t v d (16*π^2/B^4) := by
  let n := ⌊B/4⌋₊
  have nb : (n:ℝ) ≤ B/4 := Nat.floor_le (by linarith)
  have nb' : B/4 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have np : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  obtain ⟨r,q,q0,qh,e⟩ := Real.exists_int_int_abs_mul_sub_le (4*t) np
  have b : 0 < B := by linarith
  have a : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have c : (q:ℝ) ≤ n := by exact_mod_cast qh
  have w : 1/((n:ℝ)+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have g := abs_lt.mp (e.trans_lt w)
  have pr : 0 ≤ (r:ℝ) := by
    have : (-1:ℝ) < r := by nlinarith
    exact_mod_cast (show 0 ≤ r from Int.add_one_le_iff.mpr
      (by exact_mod_cast this : (-1:ℤ) < r))
  have hr : (r:ℝ) ≤ q := by
    have : (r:ℝ) < q+1 := by nlinarith
    exact_mod_cast (Int.lt_add_one_iff.mp (by exact_mod_cast this : r < q+1))
  obtain ⟨F,v,d,x,y,l,m,i,j,z1,z2,z3,z4,z5,z6⟩ :=
    approximation (B := B) pt ht a (by linarith) pr hr
  have err : π^2*(((r:ℝ)-4*t*q)/B)^2 ≤ 16*π^2/B^4 := by
    have l : |((r:ℝ)-4*t*q)/B| ≤ 4/B/B := by
      rw [abs_div, abs_of_pos b,abs_sub_comm, mul_comm (4*t)]
      refine div_le_div_of_nonneg_right (e.trans ?_) b.le
      rw [div_le_div_iff₀ (by positivity) b]; linarith
    refine le_trans (b := π^2*(4/B/B)^2) ?_ (by field_simp; nlinarith)
    have g := pow_le_pow_left₀ (abs_nonneg _) l 2
    rw [sq_abs] at g
    exact mul_le_mul_of_nonneg_left g (sq_nonneg _)
  exact ⟨q,F,v,d,a,x,y,l,m,i,j,z1,z2.trans err,z3.trans err,z4,z5,z6.trans err⟩

end ModularTime.Windings

