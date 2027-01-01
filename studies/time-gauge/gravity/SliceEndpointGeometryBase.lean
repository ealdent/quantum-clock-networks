import SliceEndpointUniformBase
import SliceContinuousActsBracket
import SliceContinuousGeometryWindow
import SliceConeCharacteristic
import SliceConeOblique

/-! # A characteristic band from an arbitrary smooth family of normal fields -/
noncomputable section
namespace ADM.Slice.Endpoint
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Cone ContinuousMeter
variable {Ω : Type} [TopologicalSpace Ω] {F : Ω → Frame} {z : Jet} {l : Cov}

omit [TopologicalSpace Ω] in
/-- Recover the inverse spatial metric using the vertical normal derivative.
The reference normal can differ from the normal being differentiated. -/
theorem recover_up (hz : z ∈ Multi.common F) (ξ₀ ξ : Ω) (l : Cov) :
    timeForm (F ξ₀) z ((F ξ).n z) •
      pull (F ξ₀) z (fderiv ℝ (F ξ).n z (0,l.smulRight ((F ξ₀).n z))) =
      (F ξ).up z l := by
  have he := congrArg (timeForm (F ξ₀) z) ((F ξ).split_formula (hz ξ) ((F ξ₀).n z))
  rw [timeForm_normal (hz ξ₀),map_add,timeForm_space (hz ξ₀),add_zero,map_smul,
    (F ξ).sym z (hz ξ),smul_eq_mul,mul_comm] at he
  rw [Sample.Binary.mixed_normal (hz ξ),pull_space (hz ξ₀),Sample.Binary.cross,
    smul_smul,← he,one_smul]

variable (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω)
  (hr : ∀ ξ, 0 < timeForm (F ξ₀) z ((F ξ).n z)) (hl : l ≠ 0)

include H hz ξ₀ in
theorem up_continuous (l : Cov) : Continuous (fun ξ => (F ξ).up z l) := by
  have hh := ((timeForm (F ξ₀) z).continuous.comp (H.normal_slice hz)).smul
    ((pull (F ξ₀) z).continuous.comp ((H.derivative_slice hz).clm_apply
      (continuous_const (y:=((0,l.smulRight ((F ξ₀).n z)) : Jet)))))
  exact hh.congr fun ξ => recover_up hz ξ₀ ξ l

def geometry : Band Ω where
  r := ⟨fun ξ => timeForm (F ξ₀) z ((F ξ).n z),
    (timeForm (F ξ₀) z).continuous.comp (H.normal_slice hz)⟩
  a := ⟨fun ξ => upper (timeForm (F ξ₀) z ((F ξ).n z))
    (l (pull (F ξ₀) z ((F ξ).n z))) (l ((F ξ).up z l)), by
      have h₁ := (timeForm (F ξ₀) z).continuous.comp (H.normal_slice hz)
      have h₂ := (l.comp (pull (F ξ₀) z)).continuous.comp (H.normal_slice hz)
      have h₃ := l.continuous.comp (up_continuous H hz ξ₀ l)
      exact (h₂.div h₁ (fun ξ => (hr ξ).ne')).add
        (h₃.div (h₁.pow 2) (fun ξ => pow_ne_zero _ (hr ξ).ne')).sqrt⟩
  b := ⟨fun ξ => lower (timeForm (F ξ₀) z ((F ξ).n z))
    (l (pull (F ξ₀) z ((F ξ).n z))) (l ((F ξ).up z l)), by
      have h₁ := (timeForm (F ξ₀) z).continuous.comp (H.normal_slice hz)
      have h₂ := (l.comp (pull (F ξ₀) z)).continuous.comp (H.normal_slice hz)
      have h₃ := l.continuous.comp (up_continuous H hz ξ₀ l)
      exact (h₂.div h₁ (fun ξ => (hr ξ).ne')).sub
        (h₃.div (h₁.pow 2) (fun ξ => pow_ne_zero _ (hr ξ).ne')).sqrt⟩
  pos := hr
  gap := fun ξ => speeds (hr ξ).ne' (directional_pos (hz ξ) hl)

theorem geometry_r (ξ : Ω) :
    (geometry H hz ξ₀ hr hl).r ξ = timeForm (F ξ₀) z ((F ξ).n z) := rfl

theorem geometry_a (ξ : Ω) :
    (geometry H hz ξ₀ hr hl).a ξ = upper (timeForm (F ξ₀) z ((F ξ).n z))
      (l (pull (F ξ₀) z ((F ξ).n z))) (l ((F ξ).up z l)) := rfl

theorem geometry_b (ξ : Ω) :
    (geometry H hz ξ₀ hr hl).b ξ = lower (timeForm (F ξ₀) z ((F ξ).n z))
      (l (pull (F ξ₀) z ((F ξ).n z))) (l ((F ξ).up z l)) := rfl

#print axioms recover_up
#print axioms up_continuous
#print axioms geometry
end ADM.Slice.Endpoint
