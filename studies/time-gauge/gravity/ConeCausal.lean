import ConeSolution

/-! # Causal dependence and uniqueness of the integral solution -/
noncomputable section
namespace ADM.Cone
open MeasureTheory Set Filter
open scoped Interval Topology
set_option maxHeartbeats 1000000

theorem triangle_sub {F G : Field} (hf : Continuous F) (hg : Continuous G) (x y : ℝ) :
    triangle (F-G) (x,y) = triangle F (x,y) - triangle G (x,y) := by
  have h (r : ℝ) :
      (∫ s in y..r, (F-G) (r,s)) = (∫ s in y..r, F (r,s)) - (∫ s in y..r, G (r,s)) :=
    intervalIntegral.integral_sub
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp only [triangle, h]
  exact intervalIntegral.integral_sub ((inner_cont hf y).intervalIntegrable _ _)
    ((inner_cont hg y).intervalIntegrable _ _)

theorem triangle_congr {a b : ℝ} {F G : Field}
    (he : ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, F (r,s) = G (r,s))
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    triangle F (x,y) = triangle G (x,y) := by
  apply intervalIntegral.integral_congr
  intro r hr
  have h := uIcc_subset_Icc hy hx hr
  exact intervalIntegral.integral_congr (fun s hs => he r h s (uIcc_subset_Icc hy h hs))

theorem op_zero {P D : Field} {a b : ℝ} (hp : Continuous P) (hd : Continuous D)
    (he : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, op P D (x,y) = D (x,y))
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    D (x,y) = 0 := by
  have ht (n : ℕ) : ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, term P D n (r,s) = D (r,s) := by
    induction n with
    | zero => intro r _ s _; rfl
    | succ n ih =>
      intro r hr s hs
      rw [term]
      refine Eq.trans ?_ (he r hr s hs)
      apply congrArg Neg.neg
      exact triangle_congr (F := P * term P D n) (G := P * D)
        (fun u hu v hv => congrArg (P (u,v) * ·) (ih u hu v hv)) hr hs
  have h := (summable hp hd (x,y)).tendsto_atTop_zero
  exact (tendsto_nhds_unique (h.congr fun n => ht n x hx y hy) tendsto_const_nhds).symm

theorem zero_on {P D : Field} {a b : ℝ} (hp : Continuous P) (hd : Continuous D)
    (he : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, D (x,y) = 0)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    series P D (x,y) = 0 := by
  refine op_zero hp (series_cont hp hd) ?_ hx hy
  intro r hr s hs
  exact (fixed hp hd (r,s)).trans (by rw [he r hr s hs, zero_sub]; rfl) |>.symm

theorem unique {P D F : Field} (hp : Continuous P) (hd : Continuous D) (hf : Continuous F)
    (eq : ∀ p, F p = D p - triangle (P*F) p) :
    F = series P D := by
  have hc := series_cont hp hd
  funext ⟨x,y⟩
  apply sub_eq_zero.mp
  apply op_zero (D := F - series P D) (a := min x y) (b := max x y) hp (hf.sub hc) _ left_mem_uIcc right_mem_uIcc
  intro r _ s _
  rw [op, Pi.neg_apply, mul_sub, triangle_sub (F := P * F) (G := P * series P D) (hp.mul hf) (hp.mul hc), Pi.sub_apply,
    eq, fixed hp hd]
  abel

#print axioms op_zero
#print axioms zero_on
#print axioms unique
end ADM.Cone
