import GowdyAxialSliceBase

/-! The spatial metric velocity at the initial slice, in either time orientation. -/
noncomputable section
namespace ADM.Gowdy.AxialSlice
open Real
open AxialTrace (Initial Development)
set_option maxHeartbeats 750000

variable {s L : ℝ} {u : ℝ → ℝ} {φ γ : Field}

/-- Diagonal rates in the x, y, z coordinates before time and metric scaling. -/
def rate (v : ℝ) : Fin 3 → ℝ := ![v^2 / 2 - v, 2 - v, v]

def velocity (ε L v : ℝ) (i j : Fin 3) : ℝ :=
  if i = j then ε * L * rate v i else 0

theorem spatial_t (hs : 0 < s) (h : Initial s u φ γ) (hφ : Regular φ) (hγ : Regular γ)
    (L x : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => AxialScale.metric L φ γ i.succ i.succ (t,x))
      (L * rate (u x) i) s := by
  fin_cases i
  · change HasDerivAt (fun t => L * base φ γ (t,x)) (L * ((u x)^2/2 - u x)) s
    have he : 2 * At φ γ (s,x) * base φ γ (s,x) = (u x)^2/2 - u x := by
      rw [At, h.dt_gamma, h.dt_phi, base_eq hs h]
      field_simp
    rw [← he]
    exact (base_t hφ (s,x) hs hγ).const_mul L
  · change HasDerivAt (fun t => L * fiberY φ (t,x)) (L * (2 - u x)) s
    have he : 2 * Bt φ (s,x) * fiberY φ (s,x) = 2 - u x := by
      rw [Bt, h.dt_phi, fiberY_eq hs h]
      dsimp
      field_simp
    rw [← he]
    exact (fiberY_t hφ (s,x) hs).const_mul L
  · change HasDerivAt (fun t => L * fiberZ φ (t,x)) (L * u x) s
    have he : 2 * Ct φ (s,x) * fiberZ φ (s,x) = u x := by
      rw [Ct, h.dt_phi, fiberZ_eq hs h]
      field_simp
    rw [← he]
    exact (fiberZ_t hφ (s,x) hs).const_mul L

private theorem along_time {f : ℝ → ℝ} {w : ℝ} (h : HasDerivAt f w s) (ε : ℝ) :
    HasDerivAt (fun τ => f (s + ε * τ)) (ε * w) 0 := by
  have ht : HasDerivAt (fun τ : ℝ => s + ε * τ) ε 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℝ)).const_mul ε).const_add s
  have hf : HasDerivAt f w (s + ε * 0) := by simpa using h
  rw [mul_comm]
  exact HasDerivAt.comp 0 hf ht

theorem off_diagonal (L : ℝ) (φ γ : Field) (s ε x : ℝ) {i j : Four} (hij : i ≠ j) :
    HasDerivAt (fun τ => AxialScale.metric L φ γ i j (s + ε * τ,x)) 0 0 := by
  rw [AxialScale.diagonal_metric L φ γ i j hij]
  exact hasDerivAt_const 0 (0 : ℝ)

theorem spatial_deriv (hs : 0 < s) (h : Initial s u φ γ) (hφ : Regular φ) (hγ : Regular γ)
    (L ε x : ℝ) (i j : Fin 3) :
    HasDerivAt (fun τ => AxialScale.metric L φ γ i.succ j.succ (s + ε * τ,x))
      (velocity ε L (u x) i j) 0 := by
  by_cases hij : i = j
  · subst j
    rw [velocity, if_pos rfl, mul_assoc]
    exact along_time (spatial_t hs h hφ hγ L x i) ε
  rw [velocity, if_neg hij]
  exact off_diagonal L φ γ s ε x (mt Fin.succ_inj.mp hij)

theorem development_deriv {hu : ContDiff ℝ 1 u} (hs : 0 < s) (h : Development s hu φ γ)
    (L ε x : ℝ) (i j : Fin 3) :
    HasDerivAt (fun τ => AxialScale.metric L φ γ i.succ j.succ (s + ε * τ,x))
      (velocity ε L (u x) i j) 0 :=
  spatial_deriv hs (AxialTrace.initial hs h) h.field.regular h.potential.regular L ε x i j

theorem area_deriv (hs : 0 < s) (hL : 0 < L) (φ γ : Field) (ε x : ℝ) :
    HasDerivAt (fun τ => AxialScale.area L φ γ (s + ε * τ,x)) (ε * L) 0 :=
  along_time (AxialScale.area_t hL φ γ hs x) ε

#print axioms rate
#print axioms velocity
#print axioms spatial_t
#print axioms off_diagonal
#print axioms spatial_deriv
#print axioms development_deriv
#print axioms area_deriv

end ADM.Gowdy.AxialSlice
