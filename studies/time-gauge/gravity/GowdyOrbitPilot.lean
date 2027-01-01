import GowdyOrbitPilotBudget

/-! # Preservation of a common-angle gap under finite calibration

Only the number of pilot sites enters the error estimate. In particular
the threshold is uniform over the data, truncation and translation angle.
-/
noncomputable section
namespace ADM.Gowdy.OrbitPilot
open OrbitPack OrbitMeter UV Finset Filter
open Real (sin cos)
open scoped Topology BigOperators
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3100
set_option maxRecDepth 3100

variable {X Y X' Y' : ℕ → ℝ} {S W : Finset ℕ} {i : ℕ} {R C ε : ℝ}

private theorem plane (a b u v p q : ℝ) (he : q^2 + p^2 = 1) :
    a^2 + b^2 ≤ 2 * ((a + u - p*v)^2 + (b + q*v)^2) + 4 * (u^2 + v^2) := by
  have he' : (q^2 + p^2)*v^2 = 1*v^2 := congrArg (· * v^2) he
  nlinarith only [sq_nonneg (a + 2*(u-p*v)),sq_nonneg (b + 2*q*v),
    sq_nonneg (u+p*v),sq_nonneg (q*v),he']

private theorem one_site (x y x' y' z z' θ : ℝ) :
    (x - (cos θ*x' + sin θ*y'))^2 + (y - (-sin θ*x' + cos θ*y'))^2 ≤
    2 * ((z - (cos θ*z' + sin θ*y'))^2 + (y - (-sin θ*z' + cos θ*y'))^2) +
      4 * ((z-x)^2 + (z'-x')^2) := by
  have h := plane (x - (cos θ*x' + sin θ*y')) (y - (-sin θ*x' + cos θ*y'))
    (z-x) (z'-x') (cos θ) (sin θ) (Real.sin_sq_add_cos_sq θ)
  rwa [show x - (cos θ*x' + sin θ*y') + (z-x) - cos θ*(z'-x') =
        z - (cos θ*z' + sin θ*y') by ring,
    show y - (-sin θ*x' + cos θ*y') + sin θ*(z'-x') =
        y - (-sin θ*z' + cos θ*y') by ring] at h

theorem distance_bound (S T : Finset ℕ) (X Y X' Y' : ℕ → ℝ) (R θ : ℝ) :
    distanceSq T X Y X' Y' θ ≤
      2 * distanceSq T (Xnew S X Y R) (Ynew S X Y R)
        (Xnew S X' Y' R) (Ynew S X' Y' R) θ + 8 * ((S.card:ℝ) / R^2) := by
  let e := fun (U V : ℕ → ℝ) => ∑ i ∈ T, (Xnew S U V R i - U i)^2
  have ha : e X Y ≤ (S.card:ℝ)/R^2 := x_disturbance S T X Y R
  have hb : e X' Y' ≤ (S.card:ℝ)/R^2 := x_disturbance S T X' Y' R
  calc
    _ ≤ 2 * distanceSq T (Xnew S X Y R) (Ynew S X Y R)
        (Xnew S X' Y' R) (Ynew S X' Y' R) θ + 4 * (e X Y + e X' Y') := by
      unfold distanceSq e
      rw [mul_sum,←sum_add_distrib,mul_sum,←sum_add_distrib]
      exact sum_le_sum fun i _ => one_site _ _ _ _ _ _ _
    _ ≤ _ := by linarith only [ha,hb]

/-- A single threshold works for any two coefficient pairs and every finite
truncation on which their original squared distance is at least ε. -/
theorem gap_eventually (S : Finset ℕ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ (X Y X' Y' : ℕ → ℝ) (T : Finset ℕ) (θ : ℝ),
      ε ≤ distanceSq T X Y X' Y' θ →
      ε/4 ≤ distanceSq T (Xnew S X Y R) (Ynew S X Y R)
        (Xnew S X' Y' R) (Ynew S X' Y' R) θ := by
  have ht : Tendsto (fun R : ℝ => (S.card:ℝ)/R^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  filter_upwards [ht.eventually_le_const (show 0 < ε/16 by positivity)] with R hR
  intro X Y X' Y' T θ h
  linarith only [hR,h,distance_bound S T X Y X' Y' R θ]

/-- The original finite witness and the pilot design may be different,
overlapping sets. A common pilot design is used on both inputs. -/
theorem finite_gap (S : Finset ℕ) (hε : 0 < ε)
    (h : ∀ T : Finset ℕ, W ⊆ T → ∀ θ : ℝ, ε ≤ distanceSq T X Y X' Y' θ) :
    ∀ᶠ R : ℝ in atTop, ∀ T : Finset ℕ, W ⊆ T → ∀ θ : ℝ,
      ε/4 ≤ distanceSq T (Xnew S X Y R) (Ynew S X Y R)
        (Xnew S X' Y' R) (Ynew S X' Y' R) θ := by
  filter_upwards [gap_eventually S hε] with R hR
  exact fun T hT θ => hR X Y X' Y' T θ (h T hT θ)

#print axioms distance_bound
#print axioms gap_eventually
#print axioms finite_gap

end ADM.Gowdy.OrbitPilot
