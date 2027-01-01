import GowdyVolumeConcentrationPure

/-! # Simultaneous spatial and field refinement with an explicit site count -/
noncomputable section
namespace ADM.Gowdy.VolumeConcentration
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set VolumeProp VolumeInfluence VolumePhase
open scoped InnerProductSpace ComplexConjugate
variable {s t h : ℝ}

open VolumeGraph

def sites (B : ℕ → ℝ) (n : ℕ) := ⌈(B n)^2 * (n+1 : ℝ)⌉₊ + (n+2)

theorem many (B : ℕ → ℝ) : Tendsto (sites B) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) (tendsto_add_atTop_nat 2)

theorem diagonal {b B : ℕ → ℝ} (hb : ∀ n, |b n| ≤ |B n|) :
    Tendsto (fun n => (b n)^2 / (sites B n : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h.inv_tendsto_atTop
  have hp : 0 < (sites B n : ℝ) := by unfold sites; positivity
  change _ ≤ ((n:ℝ)+1)⁻¹
  rw [← one_div,div_le_div_iff₀ hp (by positivity),one_mul]
  have ht : (b n)^2 ≤ (B n)^2 := sq_le_sq.mpr (hb n)
  have he : (B n)^2 * (n+1:ℝ) ≤ ↑⌈(B n)^2 * (n+1:ℝ)⌉₊ := Nat.le_ceil _
  unfold sites
  rw [Nat.cast_add]
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans
    (he.trans (le_add_of_nonneg_right (by positivity)))

def budget (m : ℕ → ℕ) (δ η : ℕ → ℝ) (hbar : ℝ) (n : ℕ) :=
  envelope (m n) (δ n) (η n) hbar n

theorem separated (m : ℕ → ℕ) (δ η : ℕ → ℝ) (hbar : ℝ) {B : ℕ → ℝ}
    (hb : ∀ n, |budget m δ η hbar n| ≤ |B n|) :
    Separated (sites B) m δ η hbar :=
  ⟨fun n => (n:ℝ),tendsto_natCast_atTop_atTop,diagonal hb⟩

theorem standard (B : ℕ → ℝ) {hbar : ℝ} (hp : hbar ≠ 0) :
    Refines atTop (sites B) (fun n => (n+2)^2) (fun n => ((n:ℝ)+2)⁻¹)
      (fun _ => hbar) (fun _ => 0) := by
  have hs : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
  have hw : Tendsto (fun n : ℕ => (↑((n+2)^2 : ℕ) : ℝ)*((n:ℝ)+2)⁻¹) atTop atTop := by
    refine hs.congr ?_
    intro n
    push_cast
    field_simp
  exact Refines.standard (many B) hs.inv_tendsto_atTop hw hp 0

#print axioms sites
#print axioms many
#print axioms diagonal
#print axioms budget
#print axioms separated
#print axioms standard

end ADM.Gowdy.VolumeConcentration
