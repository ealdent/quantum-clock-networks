import SignalInfo.Extension.Tangent

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

theorem squareTight {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (a b : ℂ)
    (e : 2*(x-y)*cross a b - den x y t * ‖b‖^2 = ‖a‖^2 * rate x y t) :
    ((x-y : ℝ) : ℂ) * a = (den x y t : ℂ) * b := by
  by_cases h : x = y
  · subst y
    have v : den x x t = x := by unfold den; ring
    simp [rate,v] at e
    rcases e with e | e
    · simp [den,e]
    · simp [e]
  have p := den_pos hx hy h ht
  rw [rate,← mul_div_assoc,eq_div_iff p.ne',cross,Complex.star_def,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,
    Complex.normSq_apply] at e
  have z : ((x-y)*a.re-den x y t*b.re)^2 + ((x-y)*a.im-den x y t*b.im)^2 = 0 := by
    linarith
  have u := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp z
  exact Complex.ext (by simpa using sub_eq_zero.mp (sq_eq_zero_iff.mp u.1))
    (by simpa using sub_eq_zero.mp (sq_eq_zero_iff.mp u.2))

def test (r t : ℝ) := (r-1) / den r 1 t

theorem testHit {a b r t : ℝ} (h : a = b*r) (p : 0 < r)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    2*(a-b)*test r t - den a b t * (test r t)^2 = rate a b t := by
  by_cases z : b = 0
  · simp [h,z,den,rate]
  have d : 0 < den r 1 t :=
    add_pos (mul_pos (sub_pos.mpr ht.2) one_pos) (mul_pos ht.1 p)
  rw [test,rate,h,show den (b*r) b t = b * den r 1 t by unfold den;ring]
  field_simp
  ring

/-- The test is chosen continuously even at a zero measurement weight. -/
theorem tightQuadratic (V W : Frame E) {x y r : E → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ j, 0 ≤ y j) (p : ∀ k, 0 < r k)
    (ratio : ∀ k, row W.val x k = row V.valᴴ y k * r k)
    (q : ∀ t ∈ Set.Ioo (0:ℝ) 1, (∑ k, rate (row W.val x k) (row V.valᴴ y k) t) =
      ∑ i, ∑ j, ‖(V.val * W.val) j i‖^2 * rate (x i) (y j) t)
    (i j : E) :
    (((x i-y j : ℝ) : ℂ) * (V.val * W.val) j i) =
      (y j : ℂ) * probe V.val W.val (fun k => r k - 1) j i := by
  let z t k := test (r k) t
  let f t := (den (x i) (y j) t : ℂ) * probe V.val W.val (z t) j i
  have cont : ContinuousAt f 0 := by
    have h (k : E) : ContinuousAt (fun t => z t k) 0 := by
      apply continuousAt_const.div
      · unfold den; fun_prop
      simp [den]
    simp only [f,probe,D,Matrix.mul_apply (M := _ * _),mul_diagonal]
    unfold den
    fun_prop
  have eq (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
      (((x i-y j : ℝ) : ℂ) * (V.val * W.val) j i) = f t := by
    have a := (evaluate V W x y (z t) t).trans
      ((sum_congr rfl fun k _ => testHit (ratio k) (p k) ht).trans (q t ht))
    have b := (sum_eq_sum_iff_of_le (s := univ) (fun i _ =>
      sum_le_sum fun j _ => square_bound (hx i) (hy j) ht
        ((V.val * W.val) j i) (probe V.val W.val (z t) j i))).mp a i (mem_univ i)
    exact squareTight (hx i) (hy j) ht _ _ ((sum_eq_sum_iff_of_le
      (fun j _ => square_bound (hx i) (hy j) ht _ _)).mp b j (mem_univ j))
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have e := tendsto_nhds_unique (tendsto_const_nhds.congr' (h.mono eq))
    (cont.continuousWithinAt (s := Set.Ioi 0))
  simpa [f,z,test,den] using e

end SignalRead.Extension
