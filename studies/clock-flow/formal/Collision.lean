import Mathlib.Analysis.InnerProductSpace.Basic

/-! Near-coincident velocities. The individual diagonal terms need
not converge by a disjoint-velocity theorem. Orthogonality of their
doubled spatial momentum intervals is enough. -/
noncomputable section
namespace ClockFlow.Scattering
open Finset Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} {l : Filter I} {T : I → E} {n : ℕ} {C a ε : ℝ}

theorem diagonal {f g : Fin n → ℝ} {Z : Fin n → E}
    (m : ∀ i j, i ≠ j → inner ℝ (Z i) (Z j) = 0)
    (u : ∀ i, ‖Z i‖ ≤ C*f i*g i)
    (p : ∀ i, (g i)^2 ≤ a)
    (j : C^2*(∑ i, (f i)^2)*a ≤ ε^2) (e : 0 ≤ ε) :
    ‖∑ i, Z i‖ ≤ ε := by
  apply le_of_sq_le_sq _ e
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  apply le_trans _ j
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  rw [inner_sum,sum_eq_single_of_mem i (mem_univ _) (fun k _ h => m i k h.symm),
    real_inner_self_eq_norm_sq]
  have w := pow_le_pow_left₀ (norm_nonneg _) (u i) 2
  rw [mul_pow,mul_pow] at w
  exact w.trans (mul_le_mul_of_nonneg_left (p i) (by positivity))

structure Cut (l : Filter I) (T : I → E) (ε : ℝ) where
  n : ℕ
  X : I → Fin n → Fin n → E
  trim : ∀ t, ‖T t-∑ i, ∑ j, X t i j‖ ≤ ε
  separate : ∀ i j, i ≠ j → Tendsto (fun t => X t i j) l (𝓝 0)
  bands : ∀ t i j, i ≠ j → inner ℝ (X t i i) (X t j j) = 0
  f : Fin n → ℝ
  g : Fin n → ℝ
  bound : ℝ
  peak : ℝ
  size : ∀ t i, ‖X t i i‖ ≤ bound*f i*g i
  top : ∀ i, (g i)^2 ≤ peak
  cost : bound^2*(∑ i, (f i)^2)*peak ≤ ε^2

theorem overlap (c : ∀ ε > 0, Nonempty (Cut l T ε)) : Tendsto T l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε h
  have z : 0 < ε/4 := by positivity
  obtain ⟨p⟩ := c _ z
  let U (i j : Fin p.n) (t : I) := if i=j then (0:E) else p.X t i j
  have u (i j : Fin p.n) : Tendsto (U i j) l (𝓝 0) := by
    by_cases e : i=j
    · simp [U,e,tendsto_const_nhds]
    simpa [U,e] using p.separate i j e
  have v : Tendsto (fun t => ∑ i, ∑ j, U i j t) l (𝓝 0) := by
    simpa using tendsto_finset_sum univ (fun i _ => tendsto_finset_sum univ
      (fun j _ => u i j))
  filter_upwards [Metric.tendsto_nhds.mp v _ z] with t b
  have y := diagonal (p.bands t) (p.size t) p.top p.cost z.le
  have s : (∑ i, ∑ j, p.X t i j) = (∑ i, ∑ j, U i j t) + ∑ i, p.X t i i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have k : p.X t i i=∑ j, if i=j then p.X t i j else 0 := by simp
    rw [k,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold U
    split <;> simp
  rw [dist_zero_right] at b ⊢
  have r := norm_le_insert' (T t) (∑ i, ∑ j, p.X t i j)
  apply r.trans_lt
  have g := p.trim t
  rw [s] at g ⊢
  linarith [norm_add_le (∑ i, ∑ j, U i j t) (∑ i, p.X t i i)]

end ClockFlow.Scattering
