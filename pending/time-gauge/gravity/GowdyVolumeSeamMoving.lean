import GowdyVolumeSeam
import GowdyVolumeSeamMovingBase

/-! # The seam estimate for the moving-coordinate regulator

The same perturbation proof applies with zero momentum drift and
both spatial squares multiplied by the exponential coefficient.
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

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {N : ℕ} {G : ZMod N × Fin 7 → E →L[ℂ] E}

theorem movingCell_control {K t h d : ℝ} {Y : E →L[ℂ] E} (ht : t ≤ h)
    (hf : ∀ i, Control Y d (G i) K) (i j : ZMod N) :
    Control Y d (movingCell G t i j) (VolumeMoving.cellBound K h) := by
  let F : ZMod 2 × Fin 7 → E →L[ℂ] E := fun a => G (if a.1 = 0 then i else j,a.2)
  have hc := VolumeMoving.scaledControl F K ht 0 Y d (fun _ _ _ _ => hf _)
  simpa only [VolumeMoving.scaledCell,F,zero_add,if_true,one_ne_zero,if_false,movingCell] using hc

theorem movingCell_sa [CompleteSpace E] (hg : ∀ i, IsSelfAdjoint (G i)) (t : ℝ)
    (i j : ZMod N) : IsSelfAdjoint (movingCell G t i j) := by
  have hq := (hg (j,1)).sub (hg (i,1))
  have hψ := (hg (j,3)).sub (hg (i,3))
  exact ((square_sa (hg (i,2))).add (pair_sa (hg (i,4)) (hg (i,6)))).add
    (scale_sa ((square_sa hq).add (pair_sa hψ (hg (i,5)))) _)
end

def movingChangeCost (m : ℕ) (δ η hbar h : ℝ) :=
  4 * VolumeMoving.cellBound (VolumeSites.size m δ η hbar) h

def movingBound (m : ℕ) (δ η hbar h : ℝ) :=
  error (movingChangeCost m δ η hbar h) (VolumeMoving.bound m δ η hbar h)
    (VolumeMoving.bound m δ η hbar h) h

theorem movingChangeCost_nonneg (m : ℕ) (δ η hbar h : ℝ) :
    0 ≤ movingChangeCost m δ η hbar h := by
  have hK : 0 ≤ VolumeSites.size m δ η hbar :=
    le_trans zero_le_one (VolumeSites.one_le_size _ _ _ _)
  exact mul_nonneg (by norm_num) (VolumeMoving.cellBound_nonneg hK _)

theorem movingBound_nonneg (m : ℕ) (δ η hbar : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ movingBound m δ η hbar h := by
  have hD := movingChangeCost_nonneg m δ η hbar h
  have hB := VolumeMoving.bound_nonneg m δ η hbar h
  unfold movingBound error
  positivity

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}
local notation "A" => lattice N m δ η hbar
local notation "F" => generators N m δ η hbar

variable {v : Space N m} {u : ℝ → Space N m} {next : ZMod N → ZMod N} {t h : ℝ}

theorem movingTotal_sa (next : ZMod N → ZMod N) (t : ℝ) :
    IsSelfAdjoint (movingTotal F next t) :=
  sum_sa (fun i => movingCell_sa (G := F) generators_sa t i (next i))

theorem movingChanged (hnext : Few next) (ht : t ≤ h) (Y : SiteOp N m) (d : ℝ)
    (hd : 0 ≤ d) (hY : ∀ i, ‖comm (F i) Y‖ ≤ d) :
    Control Y d (movingTotal F next t - (N:ℝ)⁻¹ • VolumeMoving.C A t)
      (movingChangeCost m δ η hbar h) := by
  rw [← movingTotal_next]
  have hf (i) := Control.atom (VolumeSites.one_le_size m δ η hbar)
    (generators_size N m δ η hbar i) hd (hY i)
  exact rewire_control hnext (movingCell F t) hd (movingCell_control ht hf)

theorem movingComparison (hnext : Few next) (hv : ‖v‖ = 1) (h₀ : u 0 = v)
    (hd : ∀ r, HasDerivAt u ((-Complex.I) • movingTotal F next r (u r)) r)
    (ht : |t| ≤ h) :
    |(⟪U (VolumeMoving.model A) (N:ℝ) 0 t v,
        ((N:ℝ)⁻¹ • VolumeMoving.C A t) (U (VolumeMoving.model A) (N:ℝ) 0 t v)⟫_ℂ).re -
      (⟪u t,movingTotal F next t (u t)⟫_ℂ).re| ≤ movingBound m δ η hbar h := by
  have hQ := generators_valid N m δ η hbar
  have hb := VolumeMoving.bound_nonneg m δ η hbar h
  refine stability (G := F) (VolumeMoving.model A) (N:ℝ) (movingTotal F next)
    (movingTotal_sa next) (movingChangeCost_nonneg m δ η hbar h) hb hb
    (fun _ hr => (VolumeMoving.estimates hQ hr).2)
    (VolumeMoving.estimates hQ ((le_abs_self t).trans ht)).1
    (fun _ hr => movingChanged hnext hr) hv h₀ ?_ ht
  intro r
  rw [VolumeMoving.model_P,zero_add]
  exact hd r


#print axioms movingCell_control
#print axioms movingCell_sa
#print axioms movingChangeCost
#print axioms movingBound
#print axioms movingChangeCost_nonneg
#print axioms movingBound_nonneg
#print axioms movingTotal_sa
#print axioms movingChanged
#print axioms movingComparison
end ADM.Gowdy.VolumeSeam
