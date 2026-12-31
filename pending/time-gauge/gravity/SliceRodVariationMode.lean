import SliceNeutralPointMetric
import TorusAtlasProjectUnits
import TorusClipIdentity
import LatticeTTBasis

/-! # A specific cross polarization with a marked fundamental wave -/
noncomputable section
namespace ADM.Slice.NeutralPoint
open Quantum
open scoped Real
open TorusSpace (R Point eval axis eval_ext cs)
open TorusAtlas (Atlas Coord frame modeUnit)
open TorusAtlas.Clip (Window Labels encode data_mem time time_mem recover)
open TensorForm (Ray shift)
open LatticeTT (TT pol tensor)
open LocalHessian (sine sine_eval phase)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1500000
variable {s c a h : ℝ} {u : Atlas s c}

namespace Rod

def ray : Ray := ⟨![0,0,1], Or.inr (Or.inr ⟨rfl,rfl,by decide⟩)⟩

def cross : Tensor ℝ := ![![0,1,0],![1,0,0],![0,0,0]]

theorem transverse : TT ray.val cross := by
  refine ⟨?_,?_,?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · simp [diag,Fin.sum_univ_three,cross]
  · intro j; fin_cases j <;> simp [ray,Fin.sum_univ_three,cross]

/-- Expand the required polarization in the chart's actual two-mode frame. -/
def mode : Coord :=
  ∑ i : Fin 2, (pair (pol ray.val i) cross / 2) • modeUnit (ray,i,1)

theorem frame_mode : frame mode = tensor ray.val cross (shift 1) := by
  rw [mode,map_sum]
  simp only [map_smul,TorusAtlas.Project.frame_wave,LatticeAtlas.atomTT]
  have he := LatticeTT.pol_expand (TensorForm.forward_ne ray.property) transverse
  funext i j
  conv_rhs => rw [tensor,he]
  simp only [Finset.sum_apply,tensor,Pi.smul_apply,smul_eq_mul,Finset.sum_smul,smul_smul]

theorem mode_entry : frame mode 0 1 = cs 2 := by
  rw [frame_mode]
  apply eval_ext
  intro p
  simp [tensor,cross,sine_eval,phase,shift,ray,Fin.sum_univ_three,Real.sin_add_pi_div_two]

def amp (a : ℝ) : ℝ := (a/4) / (‖mode‖ + 1)

theorem amp_pos (ha : 0 < a) : 0 < amp a := by
  unfold amp
  positivity

theorem small (ha : 0 < a) : ‖amp a • mode‖ ≤ a/4 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (amp_pos ha)]
  refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (amp_pos ha).le).trans_eq ?_
  exact div_mul_cancel₀ _ (by positivity)

#print axioms transverse
#print axioms mode_entry
#print axioms small
end Rod
end ADM.Slice.NeutralPoint
