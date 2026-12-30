import ModularTime.ChainProbe

noncomputable section
namespace ModularTime.Harmonics
open Real Set MeasureTheory Filter Topology

variable {m n k p : ℕ} {f g : ℝ → ℝ}

variable {x y : ℕ → ℝ} {a b e : ℝ}

theorem identify (dx : HasSum x (1-a^2)) (dy : HasSum y (1-b^2))
    (q : Signal p n f) (eq : observed p n f a x = observed p n f b y)
    (flat : ∀ i, i ≠ p → x i=y i) : a=b ∧ x=y := by
  have t : x p-y p = b^2-a^2 := by
    have v := (dx.sub dy).tsum_eq
    rw [tsum_eq_single p (fun i h => sub_eq_zero.mpr (flat i h))] at v
    linarith
  obtain ⟨u,h⟩ := q.properties.2.2.2
  have d := series_sub dx.summable dy.summable u
  have l : series (x-y) u = (b^2-a^2)*C p u := by
    change (∑' i, (x i-y i)*C i u) = _
    rw [tsum_eq_single p (fun i h => by rw [flat i h,sub_self,zero_mul]),t]
  have r := congrFun eq u
  unfold observed at r
  have w : (a-b)*f u = 0 := by
    linarith only [r,congrArg (fun z => S n u*z) (d.symm.trans l)]
  have ab := sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_right h)
  refine ⟨ab,?_⟩
  funext i
  by_cases j : i=p
  · rw [ab,sub_self] at t
    rw [j,sub_eq_zero.mp t]
  exact flat _ j

/-- One hidden layer, arbitrarily many unknown next frequencies.
Pair data identify the high weights, the profile rules out every lower
frequency except p, and the mass constraint cancels that last ambiguity. -/
theorem resolve (dx : HasSum x (1-a^2)) (dy : HasSum y (1-b^2))
    (ypos : ∀ k, 0 ≤ y k) (y0 : y 0=0) (x0 : ∀ k, k ≤ p → x k=0)
    (q : Signal p n f) (eq : observed p n f a x = observed p n f b y)
    (s : e^2=1) (pr : probe p n e x=probe p n e y) : a=b ∧ x=y := by
  have hi : ∀ i, p < i → x i=y i := fun i h =>
    high_equal dx.summable dy.summable q eq h
  apply identify dx dy q eq
  intro i r
  rcases lt_or_gt_of_ne r with l|l
  · rw [x0 i l.le,exclude ypos y0 x0 q.properties.2.1 s hi pr l]
  exact hi i l

theorem pole (eq : observed p n f a x = observed p n f b y)
    (w : ∃ t, S n t=0 ∧ f t ≠ 0) : a=b := by
  obtain ⟨t,h,k⟩ := w
  have r := congrFun eq t
  simp only [observed,h,zero_mul,zero_add] at r
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (mul_right_cancel₀ k r)

end ModularTime.Harmonics

