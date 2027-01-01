import SplitAxialLieBase

/-! Exact variation under independent changes in the metric and momentum entries. -/
noncomputable section
namespace ADM.Split.AxialLie
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}
open Three.BetaTest (movedSite read_moved read_movedD)
variable {z : Raw n} {u : R} {h : Cell n → ℝ}

private theorem diff_one (n : ℕ) : gridDiff n 0 r1 (1 : Cell n → ℝ) = 0 := by
  funext x
  change (2 * r1.h n)⁻¹ * ((1 : ℝ) - 1) = 0
  rw [sub_self, mul_zero]

theorem flat_read (hz : AxialData.Flat z) (hu : Dispersion.Axial (sample n u))
    (x : Cell n) : read z x (NodeShift.spatial (long u)) =
      momentumAt z x 0 0 * (2 * gridDiff n 0 r1 (sample n u) x) := by
  rw [(shape_one hz).spatial hu, diff_one, Pi.zero_apply, Pi.one_apply, mul_zero, zero_add,
    mul_one]

private theorem line_derivative (f : ℝ → ℝ) (c a : ℝ) (hf : ∀ t : ℝ, f t = c + t * a) :
    HasDerivAt f a 0 := by
  rw [show f = fun t => c + t * a from funext hf]
  simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add c)

theorem metric_line (hz : AxialData.Flat z) (hu : Dispersion.Axial (sample n u))
    (h : Cell n → ℝ) (t : ℝ) :
    (NodeShift.spatial (long u)).grid n
      (fun b => z b + t * (if b.2 = ((0,0),false) then h b.1 else 0)) =
      (NodeShift.spatial (long u)).grid n z + t *
        mean n (fun x => momentumAt z x 0 0 *
          (sample n u x * gridDiff n 0 r1 h (movedSite x) +
            2 * gridDiff n 0 r1 (sample n u) x * h (movedSite x))) := by
  let y : Raw n := fun b => z b + t * (if b.2 = ((0,0),false) then h b.1 else 0)
  have hy : Shape y (1 + t • h) := by
    intro x i j
    by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp [y, hz x, delta]
    simp [y, hz x, h0]
  have hP (x : Cell n) : momentumAt y x 0 0 = momentumAt z x 0 0 := by
    simp [momentumAt, y]
  let F := fun x => momentumAt z x 0 0 *
    (sample n u x * gridDiff n 0 r1 h (movedSite x) +
      2 * gridDiff n 0 r1 (sample n u) x * h (movedSite x))
  let e := NodeShift.spatial (long u)
  have he : (fun x => read y x e) = (fun x => read z x e) + t • F := by
    funext x
    simp only [e, F, hy.spatial hu, hP, map_add, map_smul, diff_one, Pi.add_apply,
      Pi.zero_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, flat_read hz hu]
    ring
  change mean n (fun x => read y x e) = mean n (fun x => read z x e) + t * mean n F
  rw [he, map_add, map_smul, smul_eq_mul]

theorem metric (hz : AxialData.Flat z) (hu : Dispersion.Axial (sample n u))
    (h : Cell n → ℝ) :
    HasDerivAt (fun t : ℝ => (NodeShift.spatial (long u)).grid n
        (fun b => z b + t * (if b.2 = ((0,0),false) then h b.1 else 0)))
      (mean n (fun x => momentumAt z x 0 0 *
        (sample n u x * gridDiff n 0 r1 h (movedSite x) +
          2 * gridDiff n 0 r1 (sample n u) x * h (movedSite x)))) 0 :=
  line_derivative _ _ _ (metric_line hz hu h)

theorem momentum_line (hz : AxialData.Flat z) (hu : Dispersion.Axial (sample n u))
    (s : Cell n) (a : Slot) (t : ℝ) :
    (NodeShift.spatial (long u)).grid n
      (fun b => z b + t * (if b = (s,a,true) then 1 else 0)) =
      (NodeShift.spatial (long u)).grid n z + t *
        ((count n)⁻¹ * (if a = (0,0) then 2 * gridDiff n 0 r1 (sample n u) s else 0)) := by
  let y : Raw n := fun b => z b + t * (if b = (s,a,true) then 1 else 0)
  have hy : AxialData.Flat y := by
    intro x i j
    simp [y, hz x]
  let F := fun x => if a = (0,0) then 2 * gridDiff n 0 r1 (sample n u) x else 0
  let e := NodeShift.spatial (long u)
  have he : (fun x => read y x e) = (fun x => read z x e) + t • (F * spike s) := by
    funext x
    simp only [e, flat_read hy hu, Pi.add_apply, flat_read hz hu, Pi.smul_apply,
      smul_eq_mul, Pi.mul_apply, momentumAt, y, F, spike]
    by_cases hx : x = s <;> by_cases ha : a = (0,0) <;>
      simp [hx, ha, eq_comm (a := (0,0)) (b := a)]
    ring
  change mean n (fun x => read y x e) = mean n (fun x => read z x e) + t * ((count n)⁻¹ * F s)
  rw [he, map_add, map_smul, smul_eq_mul, mean_spike]

theorem momentum (hz : AxialData.Flat z) (hu : Dispersion.Axial (sample n u))
    (s : Cell n) (a : Slot) :
    count n * coord ((NodeShift.spatial (long u)).grid n) (s,a,true) z =
      if a = (0,0) then 2 * gridDiff n 0 r1 (sample n u) s else 0 := by
  have hd := line_derivative _ _ _ (momentum_line hz hu s a)
  rw [coord, hd.deriv, mul_inv_cancel_left₀ (count_pos n).ne']

#print axioms flat_read
#print axioms metric_line
#print axioms metric
#print axioms momentum_line
#print axioms momentum
end ADM.Split.AxialLie
