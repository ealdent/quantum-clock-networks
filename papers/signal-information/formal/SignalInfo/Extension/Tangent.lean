import SignalInfo.GMT.Equivalence

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open Set
/- Equality in the integral comparison from SignalRead.compare forces
pointwise equality of the quadratic comparisons on the open interval. -/
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The scalar part is reusable for any finite stochastic comparison
satisfying the displayed quadratic bounds. -/
theorem compareTight (x y w : I → ℝ) (a b : J → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hs : ∀ i, y i = 0 → w i*x i = 0)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hs' : ∀ j, b j = 0 → a j = 0)
    (sa : ∑ i, w i*x i = ∑ j, a j) (sb : ∑ i, w i*y i = ∑ j, b j)
    (bound : ∀ t ∈ Ioo (0:ℝ) 1, (∑ j, rate (a j) (b j) t) ≤
      ∑ i, w i * rate (x i) (y i) t)
    (eq : (∑ j, rel (a j) (b j)) = ∑ i, w i * rel (x i) (y i))
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∑ j, rate (a j) (b j) t) = ∑ i, w i * rate (x i) (y i) t := by
  let f := fun t => (∑ i, w i * curve (x i) (y i) t) - ∑ j, curve (a j) (b j) t
  have c : ContinuousOn f (Icc 0 1) := by
    apply ContinuousOn.sub
    · exact continuousOn_finset_sum _ (fun i _ => curve_cont (hx i) (hy i) (hs i))
    · apply continuousOn_finset_sum
      intro j _
      simpa only [one_mul] using curve_cont (w:=1) (ha j) (hb j) (fun e => by rw [hs' j e,mul_zero])
  have d {t} (ht : t ∈ interior (Icc (0:ℝ) 1)) : HasDerivAt f
      ((1-t) * ((∑ i, w i * rate (x i) (y i) t) - ∑ j, rate (a j) (b j) t)) t := by
    rw [interior_Icc] at ht
    have h₁ := HasDerivAt.sum (u := univ) fun i _ =>
      (curve_deriv (hx i) (hy i) ht).const_mul (w i)
    have h₂ := HasDerivAt.sum (u := univ) fun j _ => curve_deriv (ha j) (hb j) ht
    convert h₁.sub h₂ using 1
    · ext
      simp only [f,Pi.sub_apply,Finset.sum_apply]
    · simp only [mul_sub,mul_sum,mul_left_comm (1-t)]
  have m := monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) 1) c
    (fun _ ht => (d ht).differentiableAt.differentiableWithinAt)
    (by
      intro u hu
      rw [(d hu).deriv]
      rw [interior_Icc] at hu
      exact mul_nonneg (sub_nonneg.mpr hu.2.le) (sub_nonneg.mpr (bound _ hu)))
  have ends : f 1 = f 0 := by
    have e : ∑ i, w i * (curve (x i) (y i) 1 - curve (x i) (y i) 0) =
        ∑ j, (curve (a j) (b j) 1 - curve (a j) (b j) 0) := by
      simp only [curve_diff,mul_add,mul_sub,sum_sub_distrib,sum_add_distrib,sa,sb,eq]
    simp only [mul_sub,sum_sub_distrib] at e
    unfold f
    linarith
  have localEq : f =ᶠ[𝓝 t] fun _ => f 0 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have p := Ioo_subset_Icc_self hs
    exact le_antisymm ((m p (right_mem_Icc.mpr zero_le_one) hs.2.le).trans_eq ends)
      (m (left_mem_Icc.mpr zero_le_one) p hs.1.le)
  have r := (d (by rwa [interior_Icc] : t ∈ interior (Icc (0:ℝ) 1))).unique
    ((hasDerivAt_const t (f 0)).congr_of_eventuallyEq localEq)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left (sub_pos.mpr ht.2).ne')).symm

theorem tangentTight {x y k : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (s : y = 0 → x = 0) :
    x*k - rel x y ≤ y * Real.exp k - x ∧
    (x*k - rel x y = y * Real.exp k - x → x = y * Real.exp k) := by
  rcases hy.eq_or_lt with z | a
  · simp [s z.symm,← z,rel]
  have p := mul_pos a (Real.exp_pos k)
  rcases hx.eq_or_lt with z | b
  · subst x
    simp [rel,p.le]
  have e : Real.log (y * Real.exp k / x) = Real.log y + k - Real.log x := by
    rw [Real.log_div p.ne' b.ne',Real.log_mul a.ne' (Real.exp_pos _).ne',Real.log_exp]
  by_cases h : y * Real.exp k / x = 1
  · rw [h,Real.log_one] at e
    have w := (div_eq_one_iff_eq b.ne').mp h
    have t : x*k - rel x y = y * Real.exp k - x := by
      unfold rel
      nlinarith
    exact ⟨t.le,fun _ => w.symm⟩
  have l := mul_lt_mul_of_pos_right (Real.log_lt_sub_one_of_pos (div_pos p b) h) b
  rw [e,sub_mul,sub_mul,div_mul_cancel₀ _ b.ne',one_mul] at l
  have t : x*k - rel x y < y * Real.exp k - x := by unfold rel; linarith
  exact ⟨t.le,fun eq => (t.ne eq).elim⟩

/-- Equality in the scalar Gibbs tangent, including the boundary p = 0. -/
theorem scalarTangentIff {p k : ℝ} (hp : 0 ≤ p) :
    p * (k - Real.log p) = Real.exp k - p ↔ p = Real.exp k := by
  constructor
  · intro e
    have h := (tangentTight (y := 1) (k := k) hp zero_le_one (by simp)).2
    simpa only [rel,Real.log_one,sub_zero,one_mul,← mul_sub] using
      h (by simpa only [rel,Real.log_one,sub_zero,one_mul,← mul_sub] using e)
  · rintro rfl
    simp

omit [DecidableEq E] in
theorem scalarTight {a b k : E → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (sa : ∑ i, a i = 1) (hs : ∀ i, b i = 0 → a i = 0)
    (bound : ∑ i, b i * Real.exp (k i) ≤ 1)
    (eq : (∑ i, a i*k i) = ∑ i, rel (a i) (b i)) (j : E) :
    a j = b j * Real.exp (k j) := by
  have w (i : E) := tangentTight (k := k i) (ha i) (hb i) (hs i)
  apply (w j).2
  refine (sum_eq_sum_iff_of_le (s := univ) (fun i _ => (w i).1)).mp ?_ j (mem_univ j)
  apply le_antisymm (sum_le_sum fun i _ => (w i).1)
  rw [sum_sub_distrib,sum_sub_distrib,sa,eq]
  linarith

end SignalRead.Extension
