import GowdyVolumeNarrow
import GowdyVolumeSubtractGround

/-! # Initial speed separation is unchanged by every common scalar cut

Only the reference instant is used. Narrow and ordinary tents live on
the same lattice and are compared with the same operator. -/
noncomputable section
namespace ADM.Gowdy.VolumeNarrow
open VolumeRotor
open VolumeTrial (product product_support)
open VolumeGraph (fixed spacing spacing_pos spacing_cover diff square square_inner)
open VolumeMoving (physical physicalT physicalV)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 380000
set_option maxRecDepth 3400
open VolumeSubtract (Cut optimal)
open VolumePhase (μ)
open Filter

section Scalars

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : VolumeProp.Model E} (d : Cut A)

theorem cut_zero (k : ℝ) {x : E} (hx : ‖x‖ = 1) :
    μ d.model x k 0 = μ A x k 0 - d.amount 0 / k^2 := by
  rw [μ,μ,VolumeProp.self,VolumeProp.self,d.form,hx,one_pow,mul_one,sub_div]

theorem cut_gap (k D : ℝ) {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : D + μ A x k 0 < μ A y k 0) :
    D + μ d.model x k 0 < μ d.model y k 0 := by
  rw [cut_zero d k hx,cut_zero d k hy,← add_sub_assoc]
  exact sub_lt_sub_right h _

end Scalars

variable {ι : Type*} {l : Filter ι} {N m : ι → ℕ} {δ b : ι → ℝ}
  [∀ i, NeZero (N i)] [∀ i, NeZero (m i)] (η : ι → ℝ) {D hbar : ℝ}
local notation "A" i => physical (lattice (N i) (m i) (δ i) (η i) hbar)
local notation "x" i => VolumeTrial.state (N i) (m i) (δ i) (η i) hbar
local notation "y" i => state (N i) (m i) (δ i) (η i) hbar

theorem separation (h : VolumeGraph.Refines l N m δ (fun _ => hbar) b)
    (hη : ∀ᶠ i in l, 0 < η i) (hD : 0 < D) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ i in l,
      μ (A i) ((y i) R) (N i) 0 ≤ VolumeTrial.cost (R*hbar) 0 ∧
      ∀ d : Cut (A i), D + μ d.model (x i) (N i) 0 < μ d.model ((y i) R) (N i) 0 := by
  obtain ⟨R,hR,he⟩ := band η h hη (add_pos hD (VolumeTrial.cost_pos hbar 0))
  obtain ⟨w,hw,hspan⟩ := h.span
  refine ⟨R,hR,?_⟩
  filter_upwards [he,hspan,hη] with i hi hs hψ
  refine ⟨hi.2,fun d => cut_gap d _ _ (VolumeTrial.state_norm _ _ _ _ _) (state_norm _ _ _ _ _ _) ?_⟩
  have hd : 0 < δ i := pos_of_mul_pos_right (hw.trans_le hs) (Nat.cast_nonneg _)
  have hb := VolumeMoving.state_bound (N i) (m i) hbar 0 hd hψ
  rw [VolumeMoving.cost_zero] at hb
  refine lt_of_le_of_lt (add_le_add le_rfl ?_) hi.1
  rw [μ,VolumeProp.self]
  exact (div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos _)))).mpr hb

theorem physical_nontrivial {n p : ℕ} [NeZero n] [NeZero p] {α β H : ℝ} :
    Nontrivial (fixed (lattice n p α β H)) := ⟨_,_,flat_ne (N:=n) (m:=p) α β H⟩

attribute [local instance] physical_nontrivial

theorem optimal_band (h : VolumeGraph.Refines l N m δ (fun _ => hbar) b)
    (hη : ∀ᶠ i in l, 0 < η i) (hD : 0 < D) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ i in l,
      let P := (optimal (A i)).model
      D + μ P (x i) (N i) 0 < μ P ((y i) R) (N i) 0 ∧
      μ P ((y i) R) (N i) 0 ≤ VolumeTrial.cost (R*hbar) 0 := by
  obtain ⟨R,hR,he⟩ := separation η h hη hD
  refine ⟨R,hR,?_⟩
  filter_upwards [he] with i hi
  refine ⟨hi.2 (optimal (A i)),?_⟩
  rw [cut_zero _ _ (state_norm _ _ _ _ _ _)]
  exact (sub_le_self _ (div_nonneg (VolumeSubtract.ground_nonneg _ _) (sq_nonneg _))).trans hi.1

#print axioms cut_zero
#print axioms cut_gap
#print axioms separation
#print axioms physical_nontrivial
#print axioms optimal_band
end ADM.Gowdy.VolumeNarrow
