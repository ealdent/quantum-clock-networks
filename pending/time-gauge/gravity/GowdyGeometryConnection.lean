import GowdyGeometryGradient

/-!
# The Levi-Civita connection in coordinates

All 64 slots are checked against the metric derivatives. Equality on
positive times suffices to compute the Ricci tensor there, since the
time and space derivatives are local.
-/

noncomputable section
namespace ADM.Gowdy
set_option maxHeartbeats 2200000
set_option maxRecDepth 2500

def slots (φ γ : Field) : Connection4 :=
  ![![![At φ γ, Ax φ γ, 0, 0],
      ![Ax φ γ, At φ γ, 0, 0],
      ![0, 0, ratioY φ γ * Bt φ, 0],
      ![0, 0, 0, ratioZ φ γ * Ct φ]],
    ![![Ax φ γ, At φ γ, 0, 0],
      ![At φ γ, Ax φ γ, 0, 0],
      ![0, 0, -(ratioY φ γ * Bx φ), 0],
      ![0, 0, 0, -(ratioZ φ γ * Cx φ)]],
    ![![0, 0, Bt φ, 0],
      ![0, 0, Bx φ, 0],
      ![Bt φ, Bx φ, 0, 0],
      ![0, 0, 0, 0]],
    ![![0, 0, 0, Ct φ],
      ![0, 0, 0, Cx φ],
      ![0, 0, 0, 0],
      ![Ct φ, Cx φ, 0, 0]]]

theorem partialD_congr {f g : Field} (h : ∀ p : ℝ × ℝ, 0 < p.1 → f p = g p)
    (p : ℝ × ℝ) (hp : 0 < p.1) (i : Four) : partialD i f p = partialD i g p := by
  fin_cases i
  · exact dt_congr h p hp
  · exact dx_congr h p hp
  · rfl
  · rfl

variable {φ γ : Field} (hφ : Regular φ) (hγ : Regular γ) (p : ℝ × ℝ) (hp : 0 < p.1)
include hφ hγ hp

theorem connection_eq (i j k : Four) :
    connection φ γ i j k p = slots φ γ i j k p := by
  have a : dt (base φ γ) p = 2 * At φ γ p * base φ γ p := (base_t hφ p hp hγ).deriv
  have b : dx (base φ γ) p = 2 * Ax φ γ p * base φ γ p := (base_x hφ p hp hγ).deriv
  have c : dt (fiberY φ) p = 2 * Bt φ p * fiberY φ p := (fiberY_t hφ p hp).deriv
  have d : dx (fiberY φ) p = 2 * Bx φ p * fiberY φ p := (fiberY_x hφ p hp).deriv
  have e : dt (fiberZ φ) p = 2 * Ct φ p * fiberZ φ p := (fiberZ_t hφ p hp).deriv
  have f : dx (fiberZ φ) p = 2 * Cx φ p * fiberZ φ p := (fiberZ_x hφ p hp).deriv
  have ha := (base_pos φ γ p).ne'
  have hy := (fiberY_pos φ p hp).ne'
  have hz := (fiberZ_pos φ p).ne'
  rw [connection_diag]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [metric, diagonal, diagonalData, partialD, slots, ratioY, ratioZ, a, b, c, d, e, f] <;>
    field_simp

theorem Ric_slots (i j : Four) :
    Ric φ γ i j p = ricci (slots φ γ) i j p := by
  have h (a b c l : Four) : partialD l (connection φ γ a b c) p =
      partialD l (slots φ γ a b c) p :=
    partialD_congr (fun q hq => connection_eq hφ hγ q hq a b c) p hp l
  simp only [Ric, ricci, h, connection_eq hφ hγ p hp]

#print axioms partialD_congr
#print axioms connection_eq
#print axioms Ric_slots

end ADM.Gowdy
