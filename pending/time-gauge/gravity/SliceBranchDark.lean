import SliceBranchMeterBase

/-! # Fixed-scale cancellation of the two saturated readings -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Branch.Dark
open Quantum Quantum.AntiWick.Infinite
open Quantum.AntiWick.Infinite.Packet (Labels Localized Balanced)
open Quantum.Osgood (shearP shearX)
variable {a p₁ p₂ h : ℝ} (ρ : TorusQuantum.Width) (j : Fin 5)
/-- A semiclassical direction for a probe at fixed Planck scale h.
All wave components vanish, so the label is translation neutral. -/
def ray (p₁ p₂ : ℝ) : Labels :=
  Sum.elim (fun _ => ⟨-1,p₁-p₂⟩) (fun _ => 0)

theorem balanced (p₁ p₂ : ℝ) : Balanced (ray p₁ p₂) := by
  intro i
  have he : Packet.paired (ray p₁ p₂) i = fun _ => 0 := by
    funext s
    simp [Packet.paired,ray]
  rw [he]
  exact hasSum_zero

def left (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (y : Labels) :=
  -(a⁻¹ * shearX ρ (y (.inl j)))

def moveP (p₁ p₂ : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (y : Labels) :=
  shearP ρ (y (.inl j)) / (p₁ - p₂)

theorem ray_inside (ha : 0 < a) (hp : p₁ ≠ p₂) :
    0 < left a ρ j (ray p₁ p₂) ∧ 0 < moveP p₁ p₂ ρ j (ray p₁ p₂) := by
  have hr := ρ.property
  simp only [left,moveP,ray,Sum.elim_inl,shearX,shearP,
    ContinuousLinearMap.smul_apply,smul_eq_mul,Complex.reCLM_apply,Complex.imCLM_apply]
  rw [mul_neg_one,mul_neg,neg_neg,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hp)]
  constructor <;> positivity

theorem silent {y : Labels} {d : ℝ} (hx : 1 ≤ d * left a ρ j y)
    (hm : 3/4 + p₂/(p₁-p₂) ≤ d * moveP p₁ p₂ ρ j y) :
    (detector a ρ j p₁ p₂).value (d • y) = 0 := by
  change symbol a ρ j p₁ p₂ (d • y) = 0
  simp only [symbol,flag,ramp,output,Pi.smul_apply,map_smul,smul_eq_mul]
  unfold left at hx
  unfold moveP at hm
  have hf : 1 ≤ 2*((d * shearP ρ (y (.inl j))-p₂)/(p₁-p₂))-1/2 := by
    rw [sub_div,mul_div_assoc]; linarith
  have he : a⁻¹ * (d * shearX ρ (y (.inl j))) ≤ -1 := by linarith
  rw [Real.smoothTransition.one_of_one_le hf,min_eq_right (by linarith),max_eq_left he]
  norm_num
#print axioms balanced
#print axioms ray_inside
#print axioms silent

end Branch.Dark

end ADM.Slice
