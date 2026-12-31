import ModularTime.AreaBare

/-! At every label the same massless covariance belongs to every listed
finite WKB domain below the cubic boundary. This is same-coordinate
comparison, distinct from propagation of one history between labels. -/
noncomputable section
namespace ModularTime.Gowdy.WKB
open Real Set Filter
open scoped Topology

def free : Cov.Family := fun _ => Cov.ref 1 0

theorem free_ground (i : ℕ) : (free i).ground := Cov.ref_ground one_pos _

theorem free_eq (z : ℝ) (i : ℕ) : family (iter 0) z i = free i := by
  simp [family,free,iter,shear,J,Euler]

theorem massless_full {z p : ℝ} (hz : 0 < z) (hp : p < 3) (n : ℕ) :
    Cov.domain p (family (iter n) z) free := by
  induction n with
  | zero =>
    have h (i : ℕ) : (family (iter 0) z i).loss (free i) = 0 := by
      rw [free_eq,Cov.loss,Cov.self (free_ground i),sub_self]
    simp [Cov.domain,budget,h]
    exact summable_zero
  | succ n ih =>
    have hd : 0 < 2*order n := Nat.mul_pos (by decide) (order_pos n)
    have hc := sq_pos_of_ne_zero (coeff_nonzero n)
    have hl := next_profile n hz
    have hi : p+1 < ((2*order n:ℕ):ℝ) := by
      unfold order;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hsmall := ((hl.small hd).eventually (gt_mem_nhds zero_lt_one)).mono
      (fun _ a => a.le)
    apply Cov.domain.transfer (family_ground _ _) (family_ground _ _) (fun i =>
      (free_ground i).phys) hsmall _ ih
    exact (budget.leading hd (by positivity)
      (fun i => Cov.nonneg (family_ground _ _ i) (family_ground _ _ i).phys) hl).mpr hi

theorem massless_bare {z p : ℝ} (hz : 0 < z) (hp : p < 3) (n : ℕ) :
    Cov.domain p (bare n z) free := by
  have h := massless_full hz hp n
  unfold Cov.domain budget at *
  apply Summable.of_norm_bounded h
  intro i
  have ha := (rpow_pos_of_pos (tick_pos i) (-p)).le
  have hh := Cov.nonneg (bare_ground n z i) (free_ground i).phys
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ha hh)]
  apply mul_le_mul_of_nonneg_left _ ha
  have hd := drop n 0 z i
  rw [free_eq,show bare 0 z i = free i by simp [bare,iter,free]] at hd
  exact hd

end ModularTime.Gowdy.WKB
