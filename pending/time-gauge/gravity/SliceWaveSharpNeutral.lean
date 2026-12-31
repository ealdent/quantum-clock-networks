import SliceWaveSharpEnergy
import SliceLocalFormMatch

/-! # Full translation-fixed Hilbert space and its dense number-bounded domain -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick (Fock basis basis_left)
namespace Particles

open scoped InnerProduct
open ContinuousLinearMap
theorem space_entry (d : X) (v : H) (μ : Occ) :
    space d v μ = phase (angle μ.sum d) * v μ := rfl

theorem space_joint : Continuous (fun p : X × H => space p.1 p.2) :=
  jointly (U:=space) (rot_continuous spacePhase (by
    intro μ
    unfold spacePhase angle
    fun_prop))

theorem space_add (d e : X) (v : H) : space (d+e) v = space d (space e v) := by
  unfold space
  rw [← rot_add]
  exact congrArg (fun f => rot f v) (funext fun μ => angle_add μ.sum d e)

theorem space_period (d : X) (i : Fin 3) (v : H) :
    space (d + Pi.single i (2*π)) v = space d v := by
  rw [space_add]
  apply congrArg (space d)
  apply lp.ext
  funext μ
  have he : angle μ.sum (Pi.single i (2*π)) = (μ.sum i:ℝ)*(2*π) := by
    simp [angle,Pi.single_apply]
  rw [space_entry,he,phase,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_mul,
    Complex.ofReal_ofNat,mul_assoc,Complex.exp_int_mul_two_pi_mul_I,one_mul]

theorem flip_axis {k : Momentum} (h : k ≠ 0) : ∃ d : X, phase (angle k d) = -1 := by
  obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := not_forall.mp (fun h' => h (funext h'))
  have hi' : (k i:ℝ) ≠ 0 := by exact_mod_cast hi
  refine ⟨Pi.single i (π/(k i:ℝ)),?_⟩
  have he : angle k (Pi.single i (π/(k i:ℝ))) = π := by
    simp [angle,Pi.single_apply]
    field_simp
  rw [he,phase,Complex.exp_pi_mul_I]

def neutral : Submodule ℂ H where
  carrier := {x | ∀ μ : Occ, μ.sum ≠ 0 → x μ = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy μ h := by change x μ + y μ = 0; rw [hx μ h,hy μ h,add_zero]
  smul_mem' c x hx μ h := by change c • x μ = 0; rw [hx μ h,smul_zero]

theorem neutral_closed : IsClosed (neutral : Set H) := by
  change IsClosed {x : H | ∀ μ : Occ, μ.sum ≠ 0 → x μ = 0}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun μ => isClosed_iInter fun _ =>
    isClosed_eq (eval_continuous μ) continuous_const

instance neutral_complete : CompleteSpace neutral := neutral_closed.completeSpace_coe

abbrev E := ↥neutral
abbrev J : E →ₗᵢ[ℂ] H := neutral.subtypeₗᵢ
abbrev project : H →L[ℂ] E := J.toContinuousLinearMap†

theorem fixed : Reduction.Fixed J space where
  stable d v := by
    apply lp.ext
    funext μ
    rw [space_entry]
    by_cases hm : μ.sum = 0
    · rw [hm,show angle 0 d = 0 by simp [angle],phase_zero,one_mul]
    rw [show J v μ = 0 from v.property μ hm,mul_zero]
  full v hv := by
    refine ⟨⟨v,fun μ hm => ?_⟩,rfl⟩
    obtain ⟨d,hd⟩ := flip_axis hm
    have h := congrArg (fun w : H => w μ) (hv d)
    dsimp only at h
    rw [space_entry,hd] at h
    linear_combination (-1/2:ℂ) * h

theorem neutral_iff (x : H) : x ∈ neutral ↔ ∀ d, space d x = x := by
  refine ⟨fun hx d => fixed.stable d ⟨x,hx⟩,fun h => ?_⟩
  obtain ⟨v,rfl⟩ := fixed.full x h
  exact v.property

theorem project_id (v : E) : project (J v) = v := by
  have hi : project ∘L J.toContinuousLinearMap = 1 :=
    J.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp J.norm_map
  exact DFunLike.congr_fun hi v

theorem project_neutral (x : H) (h : x ∈ neutral) : J (project x) = x :=
  congrArg J (project_id ⟨x,h⟩)

theorem project_orthogonal (x : H) (h : ∀ μ : Occ, μ.sum = 0 → x μ = 0) :
    project x = 0 := by
  apply ext_inner_left ℂ
  intro y
  rw [inner_zero_right,show project = J.toContinuousLinearMap† from rfl,
    adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap]
  refine (lp.hasSum_inner (𝕜:=ℂ) (J y) x).unique ?_
  refine hasSum_zero.congr_fun fun μ => ?_
  by_cases hm : μ.sum = 0
  · rw [h _ hm,inner_zero_right]
  · rw [show J y μ = 0 from y.property μ hm,inner_zero_left]

#print axioms fixed
#print axioms space_period
#print axioms project_orthogonal
end Particles
end ADM.Slice.WaveSharp
