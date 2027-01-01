import GowdyVolumeAccel
import GowdyVolumeAccelKinetic
import GowdyVolumeConvex
import GowdyVolumeTrial

/-! # Launch on the joint zero configuration

The tent can meet the edge of its support exactly. At spacing two the
neighbours already have zero amplitude. This works at every site count. -/
noncomputable section
namespace ADM.Gowdy.VolumeKick
open VolumeRotor VolumeGraph VolumeAccel VolumeTrial
open VolumeProp (U)
open VolumePhase (μ)
open scoped InnerProductSpace
set_option maxHeartbeats 1300000
set_option maxRecDepth 3250
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η : ℝ} (hbar : ℝ)
local notation "A" => lattice N m δ η hbar
local notation "v₀" => state N m δ η hbar

def Pinned (x : Space N m) : Prop := ∀ c : Config N m, x c ≠ 0 → c = 0

omit [NeZero m] in
private theorem coordinate_zero {a : ℝ} (ha : 2 ≤ a) (z : ZMod m)
    (hz : |a * (z.valMinAbs : ℝ)| < 2) : z = 0 := by
  have he : z.valMinAbs = 0 := by
    by_contra hn
    have hi : (1 : ℤ) ≤ |z.valMinAbs| := by
      have ht := abs_pos.mpr hn
      omega
    have hh : (1:ℝ) ≤ |(z.valMinAbs : ℝ)| := by exact_mod_cast hi
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ a)] at hz
    exact (not_lt.mpr (ha.trans (le_mul_of_one_le_right (by linarith) hh))) hz
  rw [← ZMod.coe_valMinAbs z,he,Int.cast_zero]

theorem state_pinned (hδ : 2 ≤ δ) (hη : 2 ≤ η) : Pinned (v₀).val := by
  intro c hc
  funext i
  have h := state_support hbar hc i
  exact Prod.ext (coordinate_zero hδ _ h.1) (coordinate_zero hη _ h.2)

variable {x : Space N m}

theorem Pinned.fields (h : Pinned x) (i : ZMod N) :
    diff (A).q i x = 0 ∧ diff (A).ψ i x = 0 := by
  have hq (j : ZMod N) : (A).q j x = 0 := by
    ext c
    rw [q_apply,PiLp.zero_apply]
    by_cases hc : x c = 0
    · rw [hc,mul_zero]
    simp [h c hc,readQ]
  have hψ (j : ZMod N) : (A).ψ j x = 0 := by
    ext c
    rw [ψ_apply,PiLp.zero_apply]
    by_cases hc : x c = 0
    · rw [hc,mul_zero]
    simp [h c hc,readPsi]
  simp only [diff,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    hq,hψ,sub_zero,smul_zero,and_self]

theorem Pinned.down_M (h : Pinned x) (i : ZMod N) :
    (A).down i ((A).M i x) = (A).M i x := by
  ext c
  rw [down_apply]
  by_cases hz : (c i).1 = 0
  · simp [readQ,hz]
  have hp : x (c + kick i (0,1)) = 0 := by
    by_contra hn
    exact hz (by simpa [kick_apply] using congrArg (fun a : Config N m => (a i).1) (h _ hn))
  have hm : x (c - kick i (0,1)) = 0 := by
    by_contra hn
    exact hz (by simpa [kick_apply] using congrArg (fun a : Config N m => (a i).1) (h _ hn))
  rw [M_apply,hp,hm,sub_zero,mul_zero,mul_zero]

theorem Pinned.moving (h : Pinned x) : VolumeMoving.V A x = 0 := by
  have he (i : ZMod N) : VolumeMoving.potential A i x = 0 := by
    obtain ⟨hq,hψ⟩ := h.fields (δ := δ) (η := η) hbar i
    rw [VolumeMoving.potential,ContinuousLinearMap.add_apply,square,square,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,hq,hψ,map_zero,map_zero,map_zero,add_zero]
  rw [VolumeMoving.V,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply]
  simp only [he,Finset.sum_const_zero,smul_zero]

private theorem moving_rate_of_zero {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (B : VolumeGraph.Lattice N E)
    (v : fixed B) (hv : VolumeMoving.V B v = 0) :
    HasDerivAt (μ (VolumeMoving.physical B) v N) 0 0 := by
  have he : VolumeMoving.physicalV B v = 0 :=
    Subtype.ext ((VolumeMoving.physicalV_apply B v).trans hv)
  have hh := (VolumeMoving.physicalSplit B).μ_derivative v N 0
  rw [VolumeProp.self,mean,he,inner_zero_right,Complex.zero_re,mul_zero,zero_div] at hh
  exact hh

theorem moving_rate (hδ : 2 ≤ δ) (hη : 2 ≤ η) :
    HasDerivAt (μ (VolumeMoving.physical A) v₀ N) 0 0 :=
  moving_rate_of_zero A v₀
    ((state_pinned (N := N) (m := m) hbar hδ hη).moving (δ := δ) (η := η) hbar)

#print axioms Pinned
#print axioms state_pinned
#print axioms Pinned.fields
#print axioms Pinned.down_M
#print axioms Pinned.moving
#print axioms moving_rate

end ADM.Gowdy.VolumeKick
