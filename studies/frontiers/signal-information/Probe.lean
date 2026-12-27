import Frontiers.signal_information.extensions.Rate

/-! Finite spectral proof of measurement monotonicity, part 2.
For each scalar test z in the measurement basis, expand V diag(z) W
in the two eigenbases. Its cross terms and squares have the required
row and column sums. -/
namespace SignalRead
open SignalInfo Matrix Finset
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]
abbrev Frame (N : Type*) [Fintype N] [DecidableEq N] := unitaryGroup N ℂ

theorem left (U : Frame N) : (U : CMat N)ᴴ * (U : CMat N) = 1 :=
  mem_unitaryGroup_iff'.mp U.property

theorem right (U : Frame N) : (U : CMat N) * (U : CMat N)ᴴ = 1 :=
  mem_unitaryGroup_iff.mp U.property

def D (z : N → ℝ) : CMat N := diagonal (fun i => (z i:ℂ))
def row (U : CMat N) (x : N → ℝ) (j : N) := ∑ i, ‖U j i‖^2 * x i
def probe (V W : CMat N) (z : N → ℝ) := V * D z * W
def cross (a b : ℂ) := (b * star a).re

omit [Fintype N] in
theorem ds (z : N → ℝ) : (D z)ᴴ = D z := by
  rw [D,diagonal_conjTranspose];simp [Pi.star_def]

theorem d_sq (z : N → ℝ) : D z * D z = D (fun i => z i ^ 2) := by
  simp [D,diagonal_mul_diagonal,sq]

theorem row_at (U : CMat N) (x : N → ℝ) (j : N) :
    (U * D x * Uᴴ) j j = row U x j := by
  simp only [D,Matrix.mul_apply (M:=U * _),mul_diagonal,conjTranspose_apply,
    row,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]
  apply sum_congr rfl
  intro i _
  rw [mul_right_comm, Complex.star_def,Complex.mul_conj']

theorem row_one (U : Frame N) (j : N) : ∑ i, ‖U.val j i‖ ^ 2 = 1 := by
  have e := row_at U.val (fun _ => 1) j
  rw [show D (fun _ : N => 1) = 1 by simp [D],Matrix.mul_one,right] at e
  simpa only [row,Complex.ofReal_re,mul_one,Matrix.one_apply_eq,Complex.one_re] using (congrArg Complex.re e).symm

omit [Fintype N] [DecidableEq N] in
theorem adj_sq (A : CMat N) (j i : N) : ‖Aᴴ i j‖ ^ 2 = ‖A j i‖^2 := by
  rw [conjTranspose_apply,norm_star]

theorem row_total (U : Frame N) (x : N → ℝ) : ∑ j, row U.val x j = ∑ i, x i := by
  unfold row
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have h := row_one (star U) i
  change ∑ j, ‖(U.val)ᴴ i j‖ ^ 2 = 1 at h
  simp only [adj_sq] at h
  rw [← Finset.sum_mul,h,one_mul]

omit [DecidableEq N] in
theorem row_ge (U : CMat N) {x : N → ℝ} (p : ∀ i, 0 ≤ x i) (j : N) :
    0 ≤ row U x j := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (p i)

theorem square_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {t : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (a b : ℂ) :
    2*(x-y)*cross a b - den x y t * ‖b‖^2 ≤ ‖a‖^2 * rate x y t := by
  by_cases e : x = y
  · subst y
    simp [rate,show den x x t = x by unfold den;ring,mul_nonneg hx (sq_nonneg ‖b‖)]
  have h := den_pos hx hy e ht
  rw [rate,← mul_div_assoc]
  apply (le_div_iff₀ h).mpr
  rw [cross,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  linarith only [sq_nonneg ((x-y)*a.re-den x y t*b.re),
    sq_nonneg ((x-y)*a.im-den x y t*b.im)]

omit [DecidableEq N] in
theorem cross_diag (A B : CMat N) (j : N) :
    ((B * Aᴴ) j j).re = ∑ i, cross (A j i) (B j i) := by
  simp only [cross,Matrix.mul_apply,conjTranspose_apply,Complex.re_sum]

theorem cross_self (a : ℂ) : cross a a = ‖a‖^2 := by
  rw [cross,Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]

omit [Fintype N] [DecidableEq N] in
theorem cross_adj (A B : CMat N) (i j : N) :
    cross (Aᴴ i j) (Bᴴ i j) = cross (A j i) (B j i) := by
  simp only [cross,conjTranspose_apply,Complex.star_def,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring

theorem row_probe (V : CMat N) (W : Frame N) (z : N → ℝ) (j : N) :
    let U := V * W.val
    let Z := probe V W.val z
    (∑ i, cross (U j i) (Z j i)) = row V z j ∧
    (∑ i, ‖Z j i‖^2) = row V (fun k => z k^2) j := by
  intro U Z
  have c : Z * Uᴴ = V * D z * Vᴴ := by
    unfold Z U probe
    rw [conjTranspose_mul,← Matrix.mul_assoc, Matrix.mul_assoc (V * D z),
      right,Matrix.mul_one]
  have q : Z * Zᴴ = V * D (fun k => z k^2) * Vᴴ := by
    unfold Z probe
    rw [conjTranspose_mul,← Matrix.mul_assoc, Matrix.mul_assoc (V * D z),right,
      Matrix.mul_one,conjTranspose_mul,ds,← Matrix.mul_assoc,Matrix.mul_assoc V,d_sq]
  constructor
  · rw [← cross_diag,c,row_at,Complex.ofReal_re]
  · simp_rw [← cross_self,← cross_diag,q,row_at,Complex.ofReal_re]

theorem col_probe (V W : Frame N) (z : N → ℝ) (i : N) :
    let U := V.val * W.val
    let Z := probe V.val W.val z
    (∑ j, cross (U j i) (Z j i)) = row W.valᴴ z i ∧
    (∑ j, ‖Z j i‖^2) = row W.valᴴ (fun k => z k^2) i := by
  have h := row_probe W.valᴴ (star V) z i
  have e : (star V).val = V.valᴴ := rfl
  have a : probe W.valᴴ V.valᴴ z = (probe V.val W.val z)ᴴ := by
    rw [probe,probe,conjTranspose_mul,conjTranspose_mul,ds,Matrix.mul_assoc]
  simpa only [e,a,← conjTranspose_mul,cross_adj,adj_sq] using h

end
end SignalRead
