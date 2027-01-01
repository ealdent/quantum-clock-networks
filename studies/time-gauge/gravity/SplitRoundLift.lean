import SplitRoundLiftBase

/-! # Uniformly bounded smooth vacuum data realizing prescribed binary samples -/
noncomputable section
namespace ADM.Split.RoundLift
open SplitLimit TorusSpace SplitADM Repeat
open AxialData (Longitudinal)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

variable {n : ℕ} {a : Cell n → ℝ} {u : R}

theorem momentum_eval (u : R) (x : Point) (i j : I) :
    eval x (momentum (AxialData.smooth 1 u 0 1) i j) =
      ![![1,0,0], ![0,(1/2 + eval x u)^2,0], ![0,0,(1/2 - eval x u)^2]] i j := by
  rw [AxialData.momentum_smooth, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    map_mul, AxialData.eval_tensor, AxialData.eval_smoothTrace, map_zero]
  have he : eval x (algebraMap ℝ R 1) = 1 := rfl
  rw [he, one_mul]
  fin_cases i <;> fin_cases j <;>
    simp [AxialData.tensor, AxialData.solve, half] <;> ring

theorem momentum_range (hb : ∀ x : Point, |eval x u| ≤ (1:ℝ)/2)
    (x : Point) (i j : I) :
    0 ≤ eval x (momentum (AxialData.smooth 1 u 0 1) i j) ∧
      eval x (momentum (AxialData.smooth 1 u 0 1) i j) ≤ 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (hb x)
  have bound (r : ℝ) (h₀ : 0 ≤ r) (h₁ : r ≤ 1) : 0 ≤ r ^ 2 ∧ r ^ 2 ≤ 1 :=
    ⟨sq_nonneg _, pow_le_one₀ h₀ h₁⟩
  have hp := bound (1/2 + eval x u) (by linarith) (by linarith)
  have hm := bound (1/2 - eval x u) (by linarith) (by linarith)
  rw [momentum_eval]
  fin_cases i <;> fin_cases j <;> first | exact hp | exact hm | simp

theorem momentum_bound (hb : ∀ x : Point, |eval x u| ≤ (1:ℝ)/2)
    (x : Point) (i j : I) : |eval x (momentum (AxialData.smooth 1 u 0 1) i j)| ≤ 1 := by
  obtain ⟨hl, hu⟩ := momentum_range hb x i j
  rw [abs_of_nonneg hl]
  exact hu

theorem restrict_eq (hs : sample n u = a) :
    restrict n (AxialData.smooth 1 u 0 1) = AxialData.data 1 a 0 1 := by
  have hz : sample n 0 = 0 := funext fun _ => map_zero _
  rw [AxialData.restrict_smooth, hs, hz]

theorem vacuum (hu : Longitudinal u) :
    let z := AxialData.smooth 1 u 0 1
    (∀ f, Torus.flat.H (state z) (minimal 0) Torus.cell f = 0) ∧
    (∀ X, Torus.flat.D (state z) Torus.cell X = 0) ∧
    (∀ m, AxialData.OnGrid (restrict m z)) := by
  have hz : Longitudinal 0 := by intro x y _; rw [map_zero, map_zero]
  have hv := AxialData.full_vacuum one_ne_zero hu hz 1
  exact ⟨hv.1, hv.2, AxialData.all_grids one_ne_zero hu hz 1⟩

/-- A smooth solution for each prescribed binary axial profile. Its component
bounds are independent of the interpolation grid. -/
theorem lift_vacuum (ha : Dispersion.Axial a) (hb : ∀ x, |a x| = (1:ℝ)/2) :
    ∃ u : R, Longitudinal u ∧ sample n u = a ∧ (∀ x : Point, |eval x u| ≤ (1:ℝ)/2) ∧
      let z := AxialData.smooth 1 u 0 1
      restrict n z = AxialData.data 1 a 0 1 ∧
      (∀ x i j, |eval x (momentum z i j)| ≤ 1) ∧
      (∀ f, Torus.flat.H (state z) (minimal 0) Torus.cell f = 0) ∧
      (∀ X, Torus.flat.D (state z) Torus.cell X = 0) ∧
      (∀ m, AxialData.OnGrid (restrict m z)) := by
  obtain ⟨u,hu,hs,hc⟩ := RoundLift.lift ha hb
  exact ⟨u, hu, hs, hc, restrict_eq hs, momentum_bound hc, vacuum hu⟩

#print axioms momentum_eval
#print axioms momentum_range
#print axioms momentum_bound
#print axioms restrict_eq
#print axioms vacuum
#print axioms lift_vacuum
end ADM.Split.RoundLift
