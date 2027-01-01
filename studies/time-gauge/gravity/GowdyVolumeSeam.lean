import GowdyVolumeSeamStability
import GowdyVolumeSeamCells

/-! # Uniform seam cost for the full rotor evolution

Changing at most two links costs a bounded amount in the extensive
wave expectation. No spatial invariance or product-state hypothesis
is imposed on the incoming vector, and the altered trajectory needs
only its initial value and the Schrödinger equation.
-/
noncomputable section
namespace ADM.Gowdy.VolumeSeam
open VolumeGraph (P C model)
open VolumeRotor (Space SiteOp lattice)
open VolumeProp
open VolumeInfluence (comm Rate pull)
open VolumeSites (Control)
open scoped InnerProductSpace
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
set_option maxRecDepth 3200

def changeCost (m : ℕ) (δ η hbar h : ℝ) :=
  4 * VolumeSites.cellBound (VolumeSites.size m δ η hbar) h

def bound (m : ℕ) (δ η hbar h : ℝ) :=
  error (changeCost m δ η hbar h) (VolumeSites.waveBound m δ η hbar h)
    (VolumeSites.forceBound m δ η hbar h) h

theorem changeCost_nonneg (m : ℕ) (δ η hbar h : ℝ) : 0 ≤ changeCost m δ η hbar h := by
  have hK : 0 ≤ VolumeSites.size m δ η hbar :=
    le_trans zero_le_one (VolumeSites.one_le_size _ _ _ _)
  exact mul_nonneg (by norm_num) (VolumeSites.cellBound_nonneg hK _)

theorem bound_nonneg (m : ℕ) (δ η hbar : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ bound m δ η hbar h := by
  have hD := changeCost_nonneg m δ η hbar h
  have hB := (VolumeSites.bounds_nonneg m δ η hbar h).1
  unfold bound error
  positivity

private theorem op_cell_control {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {N : ℕ} {G : ZMod N × Fin 7 → E →L[ℂ] E} {K t h d : ℝ} {Y : E →L[ℂ] E}
    (ht : t ≤ h) (hf : ∀ i, Control Y d (G i) K) (i j : ZMod N) :
    Control Y d (cell G t i j) (VolumeSites.cellBound K h) :=
  cell_control ht hf i j

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}
local notation "A" => lattice N m δ η hbar
local notation "F" => generators N m δ η hbar

variable {v : Space N m} {u : ℝ → Space N m} {next : ZMod N → ZMod N} {t h : ℝ}

theorem changed (hnext : Few next) (ht : t ≤ h) (Y : SiteOp N m) (d : ℝ) (hd : 0 ≤ d)
    (hY : ∀ i, ‖comm (F i) Y‖ ≤ d) :
    Control Y d (total F next t - (N:ℝ)⁻¹ • C A t) (changeCost m δ η hbar h) := by
  rw [← total_next]
  have hf (i) := Control.atom (VolumeSites.one_le_size m δ η hbar)
    (generators_size N m δ η hbar i) hd (hY i)
  exact rewire_control hnext (cell F t) hd (op_cell_control ht hf)

theorem comparison (hnext : Few next) (hv : ‖v‖ = 1) (h₀ : u 0 = v)
    (hd : ∀ r, HasDerivAt u ((-Complex.I) • ((P A + total F next r) (u r))) r)
    (ht : |t| ≤ h) :
    |(⟪U (model A) (N:ℝ) 0 t v,
        ((N:ℝ)⁻¹ • C A t) (U (model A) (N:ℝ) 0 t v)⟫_ℂ).re -
      (⟪u t,total F next t (u t)⟫_ℂ).re| ≤ bound m δ η hbar h := by
  have hQ := generators_valid N m δ η hbar
  have hb := VolumeSites.bounds_nonneg m δ η hbar h
  exact stability (G := F) (model A) (N:ℝ) (total F next) (total_sa next)
    (changeCost_nonneg m δ η hbar h) hb.1 hb.2
    (fun _ hr => (hQ.estimates hr).2) (hQ.estimates ((le_abs_self t).trans ht)).1
    (fun _ hr => changed hnext hr) hv h₀ hd ht


#print axioms changeCost
#print axioms bound
#print axioms changeCost_nonneg
#print axioms bound_nonneg
#print axioms changed
#print axioms comparison
end ADM.Gowdy.VolumeSeam
