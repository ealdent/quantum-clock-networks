import GowdyVolumeKickLimitCells
import GowdyVolumeConcentrationVariance
import GowdyVolumeMovingSites

/-! # Size-independent control of both Hamiltonian families -/
noncomputable section
namespace ADM.Gowdy.VolumeKickLimit
open Filter Set VolumeProp VolumeAccel
open VolumePhase (μ)
open VolumeSites (Control CellControl Distant)
open VolumeInfluence (comm)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A : Model E} {N : ℕ} [NeZero N]

theorem of_cells {G : ZMod N × Fin 7 → E →L[ℂ] E} {K B H : ℝ}
    (hK : 1 ≤ K) (hn : ∀ i, ‖G i‖ ≤ K) (hc : Distant G)
    {Z W : ℝ → ZMod N → E →L[ℂ] E}
    (hZ : ∀ t ≤ 1, CellControl G K (Z t) B)
    (hW : ∀ t ≤ 1, CellControl G K (W t) H)
    (hC : ∀ t, (N:ℝ)⁻¹ • A.C t = ∑ i, Z t i)
    (hY : ∀ r, ham A N r = ∑ i, W r i)
    (hp : ∀ t, A.P t = ∑ i, G (i,2) ∨ A.P t = 0) :
    Bounds A N B (8*K*B) (8*K*H) := by
  intro r hr t ht
  have hy (i) : ‖comm (G i) (ham A N r)‖ ≤ 8*K*H := by
    rw [hY]
    exact (hW r hr).bound hK hn hc i
  have hd := (norm_nonneg _).trans (hy (0,0))
  have hh := cell_control (hZ t ht) hK hn hc hd hy (hC t)
  refine ⟨hh.1,?_⟩
  rcases hp t with h|h
  · rw [h]
    exact hh.2
  have hb := hh.2.nonneg
  rw [h,bracket,zero_mul,mul_zero,sub_zero,smul_zero]
  exact ⟨by rw [norm_zero]; exact hb,
    by rw [VolumeInfluence.comm,zero_mul,mul_zero,sub_zero,norm_zero]; exact mul_nonneg hb hd⟩

open VolumeRotor (Space lattice)
open VolumeVariance (Q)

variable {m : ℕ} [NeZero m] (δ η hbar : ℝ)
local notation "L" => lattice N m δ η hbar
local notation "K" => VolumeSites.size m δ η hbar
local notation "G₀" => VolumeSites.X N m δ η hbar (Q N m δ η)
local notation "B₀" => VolumeSites.cellBound (K) 1
local notation "B₁" => VolumeMoving.cellBound (K) 1

theorem original_bounds :
    Bounds (VolumeGraph.model L) N (B₀) (8*(K)*(B₀)) (8*(K)*((K)+(B₀))) := by
  have hv := VolumeConcentration.valid (N := N) (m := m) δ η hbar
  refine of_cells (G := G₀) (Z := VolumeSites.scaledCell (G₀))
    (W := VolumeSites.hamCell (G₀)) (VolumeSites.one_le_size _ _ _ _)
    hv.size_bound hv.distant (fun _ ht => VolumeSites.scaledControl _ _ ht)
    (fun _ ht => VolumeSites.hamControl _ _ ht) (fun t => VolumeSites.C_sum t)
    (fun r => VolumeSites.ham_sum r) ?_
  intro t
  left
  change VolumeGraph.P L = _
  rw [VolumeGraph.P,Finset.smul_sum]
  rfl

theorem moving_bounds :
    Bounds (VolumeMoving.model L) N (B₁) (8*(K)*(B₁)) (8*(K)*(B₁)) := by
  have hv := VolumeConcentration.valid (N := N) (m := m) δ η hbar
  refine of_cells (G := G₀) (Z := VolumeMoving.scaledCell (G₀))
    (W := VolumeMoving.scaledCell (G₀)) (VolumeSites.one_le_size _ _ _ _)
    hv.size_bound hv.distant (fun _ ht => VolumeMoving.scaledControl _ _ ht)
    (fun _ ht => VolumeMoving.scaledControl _ _ ht) (fun t => VolumeMoving.C_sum t) ?_
    (fun _ => Or.inr rfl)
  intro r
  rw [VolumeMoving.model_ham,VolumeMoving.C_sum (Q := Q N m δ η)]

#print axioms of_cells
#print axioms original_bounds
#print axioms moving_bounds

end ADM.Gowdy.VolumeKickLimit
