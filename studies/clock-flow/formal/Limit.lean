import ClockFlow.Trajectory

/-! Allow the set of positions, the payload dimension and all the probes
to change with the refinement. No exchange of dimension and energy limits. -/
noncomputable section
namespace ClockFlow.Fine
open Filter Topology

variable {P : ℕ → Type*} [∀ n, Fintype (P n)] {p H Z : (n : ℕ) → P n → ℝ} {r : ℝ}

def Vanishes (f : ℕ → ℝ) := Tendsto f atTop (𝓝 0)

theorem equivalence (a : ∀ n i, 0 < p n i) (b : ∀ n i, 0 < Z n i)
    (g : ∀ n i, load2 (H n i) (Z n i) ≤ 1)
    (fine : Vanishes (fun n => resolution (p n) (Z n))) :
    Vanishes (fun n => signal (p n) (H n) (Z n)) ↔
    Vanishes (fun n => scatter (p n) (H n) (Z n)) := by
  constructor
  · intro h
    apply squeeze_zero _ (fun n => (certificate (a n) (b n) (g n)).2.1)
    · unfold Vanishes at h fine
      simpa only [score,mul_zero,add_zero] using (h.const_mul 3).add (fine.const_mul 2)
    intro n
    apply Finset.sum_nonneg
    intro i _
    rw [← error_sq]
    exact mul_nonneg (a n i).le (sq_nonneg _)
  intro h
  apply squeeze_zero (fun n => (certificate (a n) (b n) (g n)).1)
    (fun n => (certificate (a n) (b n) (g n)).2.2.1)
  unfold Vanishes at h
  simpa only [mul_zero] using h.const_mul 6

theorem vanishing_bounds (fine : Vanishes (fun n => resolution (p n) (Z n)))
    (test : Vanishes (fun n => signal (p n) (H n) (Z n))) (r : ℝ) :
    Vanishes (fun n => bound (p n) (H n) (Z n) r) ∧
    Vanishes (fun n => 2*(score (p n) (H n) (Z n) + bound (p n) (H n) (Z n) r ^ 2)) := by
  unfold Vanishes at *
  have s : Tendsto (fun n => score (p n) (H n) (Z n)) atTop (𝓝 0) := by
    simpa only [score,mul_zero,add_zero] using (test.const_mul 3).add (fine.const_mul 2)
  have d : Tendsto (fun n => bound (p n) (H n) (Z n) r) atTop (𝓝 0) := by
    simpa only [bound,Real.sqrt_zero,mul_zero,add_zero] using
      (s.sqrt.const_mul (2*r)).add (fine.sqrt.const_mul (4*r))
  exact ⟨d,by simpa using (s.add (d.pow 2)).const_mul 2⟩

theorem convergence {G : ℕ → Type*} [∀ n, NormedAddCommGroup (G n)]
    [∀ n, InnerProductSpace ℂ (G n)] [∀ n, FiniteDimensional ℂ (G n)]
    {F : (n : ℕ) → P n → G n →ₗ[ℂ] G n} {V : (n : ℕ) → P n → G n ≃ₗᵢ[ℂ] G n}
    (a : ∀ n i, 0 < p n i) (norm : ∀ n, ∑ i, p n i = 1)
    (pr : 0 < r) (b : ∀ n i, 0 < Z n i) (e : ∀ n i, Z n i = r*p n i)
    (s : ∀ n, (∑ i, demand (H n i) (Z n i)) ≤ Real.pi/2)
    (f : ∀ n i, 2*Z n i ≤ 1)
    (fine : Vanishes (fun n => resolution (p n) (Z n)))
    (test : Vanishes (fun n => signal (p n) (H n) (Z n)))
    (t : ∀ n i, (F n i).IsSymmetric) (c : ∀ n i, small (F n i))
    (gate : ∀ n i, Gate (F n i) (H n i) (Z n i) (V n i))
    (l : (n : ℕ) → List (P n)) (nd : ∀ n, (l n).Nodup)
    (u : (n : ℕ) → G n) (unit : ∀ n, ‖u n‖ = 1) :
    Vanishes (fun n => ‖run (fun i => ⇑(V n i)) (l n) (u n) -
      run (ideal (t n) (Z n)) (l n) (u n)‖) := by
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (vanishing_bounds fine test r).1
  intro n
  simpa only [unit,mul_one] using
    all_words (a n) (norm n) pr (b n) (e n) (s n) (f n) (t n) (c n) (gate n) (l n) (nd n) (u n)

end ClockFlow.Fine
