import Frontiers.Extension.RankPlan
import Frontiers.signal_information.extensions.Extremes

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology InformationGraph
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

/-- A comparison using only shifted determinants. The derivative of
the shifted sum of x log x is the logarithm of the product plus n. -/
def xlog (x : Fin n → ℝ) (t : ℝ) := ∑ i, (x i+t)*Real.log (x i+t)

theorem xlogDeriv {x : Fin n → ℝ} (a : ∀ i, 0 ≤ x i) {t : ℝ} (h : 0 < t) :
    HasDerivAt (xlog x) (Real.log (∏ i, (x i+t)) + n) t := by
  have p (i : Fin n) : x i+t ≠ 0 := (add_pos_of_nonneg_of_pos (a i) h).ne'
  have d (i : Fin n) : HasDerivAt (fun r => (x i+r)*Real.log (x i+r))
      (Real.log (x i+t)+1) t := by
    have k := (hasDerivAt_id' t).const_add (x i)
    convert k.mul (k.log (p i)) using 1
    field_simp [p i]
  rw [Real.log_prod _ _ (fun i _ => p i)]
  have v := HasDerivAt.sum (u := univ) (fun i _ => d i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at v
  convert v using 1
  ext r
  simp [xlog,Finset.sum_apply]

theorem xlogBound {x y : Fin n → ℝ} (a : ∀ i, 0 ≤ x i) (b : ∀ i, 0 ≤ y i)
    (m : ∑ i, x i = ∑ i, y i) {t : ℝ} (h : 0 < t) :
    t * (xlog x t - xlog y t) ≤ ∑ i, (x i)^2 := by
  have k (i : Fin n) : t*((x i+t)*Real.log (x i+t) - (y i+t)*Real.log (y i+t)) ≤
      (x i)^2 + (x i-y i)*(t+t*Real.log t) := by
    have u := scalar_tangent t (Real.log (x i+t)) h.le
    rw [Real.exp_log (add_pos_of_nonneg_of_pos (a i) h)] at u
    have v := scalar_tangent (y i+t) (Real.log t) (add_nonneg (b i) h.le)
    rw [Real.exp_log h] at v
    linarith only [mul_le_mul_of_nonneg_left u (add_nonneg (a i) h.le),
      mul_le_mul_of_nonneg_left v h.le]
  have z := sum_le_sum (s := univ) (fun i _ => k i)
  simpa only [xlog,← Finset.mul_sum,sum_add_distrib,← Finset.sum_mul,sum_sub_distrib,
    m,sub_self,zero_mul,add_zero] using z

theorem productOrder {x y : Fin n → ℝ} (a : ∀ i, 0 ≤ x i) (b : ∀ i, 0 ≤ y i)
    (m : ∑ i, x i = ∑ i, y i)
    (p : ∀ t : ℝ, 0 < t → ∏ i, (y i+t) < ∏ i, (x i+t)) :
    -(∑ i, y i*Real.log (y i)) < -(∑ i, x i*Real.log (x i)) := by
  have c (z : Fin n → ℝ) : Continuous (xlog z) :=
    continuous_finset_sum _ fun i _ =>
      Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  let f := fun t => xlog x t - xlog y t
  have u : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) ((c x).sub (c y)).continuousOn
    rw [interior_Ici]
    intro t ht
    have h : 0 < t := ht
    rw [show deriv f t = _ from ((xlogDeriv a h).sub (xlogDeriv b h)).deriv]
    exact sub_pos.mpr (add_lt_add_right
      (Real.log_lt_log (prod_pos fun i _ => add_pos_of_nonneg_of_pos (b i) h) (p t h)) _)
  have e : f 0 < f 1 := u (by simp) (by simp) zero_lt_one
  suffices f 0 < 0 by simpa [f,xlog,sub_neg] using this
  by_contra! r
  have v : 0 < f 1 := r.trans_lt e
  obtain ⟨t,l,k⟩ := exists_gt (max 1 ((∑ i, (x i)^2) / f 1)) |>.imp fun _ h => max_lt_iff.mp h
  have t0 : 0 < t := zero_lt_one.trans l
  exact (not_lt_of_ge (xlogBound a b m t0)) (((div_lt_iff₀ v).mp k).trans
    (mul_lt_mul_of_pos_left (u (by simp) t0.le l) t0))

theorem shiftedDet (h : M.IsHermitian) (t : ℝ) :
    (shiftI t M).det.re = ∏ i, (h.eigenvalues i+t) := by
  let U := h.eigenvectorUnitary
  let a := h.eigenvalues
  have e : D (fun i => a i+t) = D a + t • (1 : CMat (Fin n)) := by
    ext i j
    by_cases b : i = j <;> simp [D,b,Complex.real_smul]
  have f : shiftI t M = U.val * D (fun i => a i+t) * U.valᴴ := by
    rw [shiftI,e,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,right,← show M = U.val * D a * U.valᴴ from spec h]
  rw [f,det_mul,det_mul,mul_right_comm,← det_mul,right,det_one,one_mul,D,
    det_diagonal,← Complex.ofReal_prod,Complex.ofReal_re]

theorem posFromShift (h : M.IsHermitian) (e : ∀ t : ℝ, 0 ≤ t → 0 < (shiftI t M).det.re) :
    M.PosDef := by
  apply h.posDef_iff_eigenvalues_pos.mpr
  intro i
  by_contra! l
  have u := e _ (neg_nonneg.mpr l)
  rw [shiftedDet h,prod_eq_zero (mem_univ i) (by simp)] at u
  exact lt_irrefl _ u

theorem detOrder {N : CMat (Fin n)} (a : M.PosSemidef) (b : N.PosSemidef)
    (t : M.trace = 1) (u : N.trace = 1)
    (h : ∀ r : ℝ, 0 < r → (shiftI r M).det.re < (shiftI r N).det.re) :
    vNEntropy a.isHermitian < vNEntropy b.isHermitian := by
  apply productOrder b.eigenvalues_nonneg a.eigenvalues_nonneg
    ((spectrum_sum _ u).trans (spectrum_sum _ t).symm)
  simpa only [shiftedDet a.isHermitian,shiftedDet b.isHermitian] using h

end SignalRead.Extension
