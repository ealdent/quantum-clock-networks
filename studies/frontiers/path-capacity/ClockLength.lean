import Frontiers.path_capacity.extensions.OrbitVariance

/-! Angle length equals energy standard deviation on a unit time
interval (Anandan–Aharonov geometry, orthogonal states π/2 apart).
The proof uses all finite ordered partitions, without differentiating
arccos at one. -/
namespace PathClock
open Real Matrix SignalInfo SignalRead PathMoments PathCode Finset Filter Topology
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Clock
variable {d : ℕ} (C : Clock d)

theorem second_order (b : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ) * sin (C.distance (b/n)))^2) atTop
      (𝓝 (C.variance * b^2)) := by
  let f := fun (i j : Fin d) (n : ℕ) => 2*(C.p i*C.p j) *
    ((n:ℝ) * sin (((C.energy j-C.energy i)/2*b)/n))^2
  have u (n : ℕ) : ((n:ℝ)*sin (C.distance (b/n)))^2 = ∑ i, ∑ j, f i j n := by
    rw [mul_pow,C.sine_squared,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    unfold f
    rw [show (C.energy j-C.energy i)*(b/n)/2 = ((C.energy j-C.energy i)/2*b)/n by ring]
    ring
  simp only [u,← C.two_draws,Finset.sum_mul]
  apply tendsto_finset_sum
  intro i _
  apply tendsto_finset_sum
  intro j _
  have k := ((sine_limit ((C.energy j-C.energy i)/2*b)).pow 2).const_mul (2 * (C.p i*C.p j))
  rw [mul_pow ((C.energy j-C.energy i)/2) b,← mul_assoc (2*(C.p i*C.p j)) _ (b^2)] at k
  exact k

theorem rate : linear_speed C.distance C.spread := by
  apply speed_of_sine C.distance_zero C.regular.continuousAt
  intro b hb
  have t (s : ℝ) : 0 ≤ sin (C.distance s) :=
    sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
  have k := (C.second_order b).sqrt
  simp only [Real.sqrt_mul C.variance_pos,Real.sqrt_sq hb,
    Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (t _))] at k
  exact k

theorem length_iff [NeZero d] (L : ℝ) : C.source.budget L ↔ C.spread ≤ L :=
  orbit_length _ C.elapsed C.rate (sqrt_nonneg _) L

end Clock
end
end PathClock
