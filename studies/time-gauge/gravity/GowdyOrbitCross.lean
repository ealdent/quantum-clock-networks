import GowdyOrbitLimitWeight

/-!
# Exact mixed-amplitude inner products after the common Gowdy projection

When the product of the two scales is a square, each angular cross term
agrees with that at a common amplitude. Only the two angle-independent
squared norms change. The finite identity passes to square-summable data
by convergence of the projected vectors.
-/
noncomputable section
namespace ADM.Gowdy.OrbitCross
open Filter Finset UV
open Real (sin cos exp)
open scoped InnerProductSpace Topology BigOperators
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2900
set_option maxRecDepth 3200

variable {r R t : ℝ}

private theorem scaled (S : Finset ℕ) (X Y : ℕ → ℝ) (r : ℝ) :
    OrbitPack.projection S X Y r =
      OrbitPack.projection S (fun i => r * X i) (fun i => r * Y i) 1 := by
  have he : OrbitPack.data S X Y r =
      OrbitPack.data S (fun i => r * X i) (fun i => r * Y i) 1 := by
    apply Subtype.ext
    funext i
    simp only [OrbitPack.data,OrbitPack.label,one_mul]
  rw [OrbitPack.projection,OrbitPack.projection,OrbitPack.input,OrbitPack.input,he]

private theorem site (x y u v θ : ℝ) (h : r*R = t^2) :
    -(1:ℝ)^2 / 4 * ((r*x - (cos θ * (R*u) + sin θ * (R*v)))^2 +
      (r*y - (-sin θ * (R*u) + cos θ * (R*v)))^2) =
    (t^2-r^2)/4 * (x^2+y^2) + (t^2-R^2)/4 * (u^2+v^2) +
      -t^2/4 * ((x - (cos θ * u + sin θ * v))^2 + (y - (-sin θ * u + cos θ * v))^2) := by
  linear_combination
    ((x * (cos θ * u + sin θ * v) + y * (-sin θ * u + cos θ * v))/2) * h +
      ((t^2-R^2)/4 * (u^2+v^2)) * Real.sin_sq_add_cos_sq θ

theorem mixed_finite (S : Finset ℕ) (X Y X' Y' : ℕ → ℝ) (h : r*R = t^2) :
    ⟪OrbitPack.projection S X Y r,OrbitPack.projection S X' Y' R⟫_ℂ =
      (exp ((t^2-r^2)/4 * ∑ i ∈ S, (X i^2 + Y i^2)) : ℂ) *
      (exp ((t^2-R^2)/4 * ∑ i ∈ S, (X' i^2 + Y' i^2)) : ℂ) *
      ⟪OrbitPack.projection S X Y t,OrbitPack.projection S X' Y' t⟫_ℂ := by
  have he (θ : ℝ) :
      exp (-(1:ℝ)^2/4 * OrbitPack.distanceSq S
        (fun i => r * X i) (fun i => r * Y i)
        (fun i => R * X' i) (fun i => R * Y' i) θ) =
      exp ((t^2-r^2)/4 * ∑ i ∈ S, (X i^2 + Y i^2)) *
      exp ((t^2-R^2)/4 * ∑ i ∈ S, (X' i^2 + Y' i^2)) *
      exp (-t^2/4 * OrbitPack.distanceSq S X Y X' Y' θ) := by
    simp only [←Real.exp_add]
    apply congrArg exp
    simp only [OrbitPack.distanceSq,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun i _ => site _ _ _ _ _ h
  rw [scaled S X Y r,scaled S X' Y' R,OrbitPack.cross,OrbitPack.cross]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,mul_div_assoc,Complex.ofReal_mul,Complex.ofReal_mul]

variable {X Y X' Y' : ℕ → ℝ}

private theorem factor_tendsto (hs : Summable (fun i => X i ^ 2 + Y i ^ 2)) (t r : ℝ) :
    Tendsto (fun n => (exp ((t^2-r^2)/4 * ∑ i ∈ range n, (X i^2 + Y i^2)) : ℂ))
      atTop (𝓝 (exp ((t^2-r^2)/4 * ∑' i, (X i^2 + Y i^2)) : ℂ)) :=
  ((Complex.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp
    (hs.hasSum.tendsto_sum_nat.const_mul ((t^2-r^2)/4))

/-- The mixed-scale formula applies also at zero amplitude and for
nonpositive scales whenever the stated product identity holds. -/
theorem mixed (hs : Summable (fun i => X i ^ 2 + Y i ^ 2))
    (ht : Summable (fun i => X' i ^ 2 + Y' i ^ 2)) {r R t : ℝ} (h : r*R = t^2) :
    ⟪OrbitLimit.projection X Y r,OrbitLimit.projection X' Y' R⟫_ℂ =
      (exp ((t^2-r^2)/4 * ∑' i, (X i^2 + Y i^2)) : ℂ) *
      (exp ((t^2-R^2)/4 * ∑' i, (X' i^2 + Y' i^2)) : ℂ) *
      ⟪OrbitLimit.projection X Y t,OrbitLimit.projection X' Y' t⟫_ℂ := by
  have h₁ := (OrbitLimit.projection_tendsto hs r).inner (𝕜 := ℂ)
    (OrbitLimit.projection_tendsto ht R)
  have h₂ := (OrbitLimit.projection_tendsto hs t).inner (𝕜 := ℂ)
    (OrbitLimit.projection_tendsto ht t)
  apply tendsto_nhds_unique h₁
  refine (((factor_tendsto hs t r).mul (factor_tendsto ht t R)).mul h₂).congr fun n => ?_
  exact (mixed_finite (range n) X Y X' Y' h).symm

#print axioms mixed_finite
#print axioms mixed

end ADM.Gowdy.OrbitCross
