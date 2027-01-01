import GowdyAxialTrace
import GowdyAxialScale

/-! Initial scaled metric and orbit area at a constant-field slice. -/
noncomputable section
namespace ADM.Gowdy.AxialSlice
open Real
open AxialTrace (Initial Development)
set_option maxHeartbeats 750000

variable {s L : ℝ} {u : ℝ → ℝ} {φ γ : Field}

theorem base_eq (hs : 0 < s) (h : Initial s u φ γ) (x : ℝ) :
    base φ γ (s,x) = s := by
  rw [base, h.gamma, h.phi, show 2 * log s - log s = log s by ring, exp_log hs]

theorem fiberY_eq (hs : 0 < s) (h : Initial s u φ γ) (x : ℝ) :
    fiberY φ (s,x) = s := by
  rw [fiberY, h.phi, exp_neg, exp_log hs]
  change s^2 * s⁻¹ = s
  field_simp

theorem fiberZ_eq (hs : 0 < s) (h : Initial s u φ γ) (x : ℝ) :
    fiberZ φ (s,x) = s := by
  rw [fiberZ, h.phi, exp_log hs]

theorem metric_eq (hs : 0 < s) (hLs : L * s = 1) (h : Initial s u φ γ)
    (x : ℝ) (i j : Four) :
    AxialScale.metric L φ γ i j (s,x) = if i = j then (if i = 0 then -1 else 1) else 0 := by
  by_cases hij : i = j
  · subst j
    rw [AxialScale.metric_apply, Gowdy.metric, diagonal, if_pos rfl, if_pos rfl]
    fin_cases i <;>
      simp [diagonalData, base_eq hs h, fiberY_eq hs h, fiberZ_eq hs h, hLs]
  rw [AxialScale.diagonal_metric L φ γ i j hij, if_neg hij]
  rfl

/-- Spatial coordinate i occupies row and column i+1 of the four-metric. -/
theorem spatial_metric (hs : 0 < s) (hLs : L * s = 1) (h : Initial s u φ γ)
    (x : ℝ) (i j : Fin 3) :
    AxialScale.metric L φ γ i.succ j.succ (s,x) = if i = j then 1 else 0 := by
  simp only [metric_eq hs hLs h, if_neg (Fin.succ_ne_zero i), Fin.succ_inj]

theorem area_one (hs : 0 < s) (hL : 0 < L) (hLs : L * s = 1) (φ γ : Field) (x : ℝ) :
    AxialScale.area L φ γ (s,x) = 1 :=
  (AxialScale.area_eq hL φ γ (s,x) hs).trans hLs

theorem area_pos (hs : 0 < s) (hL : 0 < L) (φ γ : Field) (x : ℝ) :
    0 < AxialScale.area L φ γ (s,x) := by
  rw [AxialScale.area_eq hL φ γ (s,x) hs]
  exact mul_pos hL hs

#print axioms base_eq
#print axioms fiberY_eq
#print axioms fiberZ_eq
#print axioms metric_eq
#print axioms spatial_metric
#print axioms area_one
#print axioms area_pos

end ADM.Gowdy.AxialSlice
