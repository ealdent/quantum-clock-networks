import SliceTrivializeMarks
import SliceEventsRegularBase

/-! # Regularity at zeros suffices for the local test domain -/
noncomputable section
namespace ADM.Slice.Trivialize
open Pair Filter Set
open ContinuousMeter (Readout N SmoothFamily Along)
open Endpoint.TwoSite (FitsAt Fits Pulses periodic probe)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 1800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A G : Surface} {U : Set Surface}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟}

/-- Norm decay is tested only for domain sections vanishing at the base
surface, and only on the finite-dimensional family of constant translations. -/
def ZeroRegular (U : Set Surface) (𝒟 : Submodule ℂ (Surface → E)) : Prop :=
  ∀ A ∈ U, ∀ Ψ : ↥𝒟, Ψ.val A = 0 →
    Tendsto (fun d : V => ‖Ψ.val (fun y => A y + d)‖) (𝓝 0) (𝓝 0)

variable {T : Transport E}

theorem ZeroRegular.fixed (hz : ZeroRegular U 𝒟) (T : Transport E) :
    ZeroRegular U (T.space 𝒟) := by
  intro A hA Φ h0
  obtain ⟨Ψ,rfl⟩ := (T.coord 𝒟).surjective Φ
  rw [T.coord_apply, map_eq_zero_iff _ (T.move 0 A).injective] at h0
  simpa only [T.coord_apply,LinearIsometryEquiv.norm_map] using hz A hA Ψ h0

theorem zeroRegular_iff (T : Transport E) :
    ZeroRegular U (T.space 𝒟) ↔ ZeroRegular U 𝒟 := by
  refine ⟨fun hz A hA Ψ h0 => ?_,fun h => h.fixed T⟩
  have he := hz A hA (T.coord 𝒟 Ψ) (by rw [T.coord_apply,h0,map_zero])
  simpa only [T.coord_apply,LinearIsometryEquiv.norm_map] using he

/-- Subtract a permitted constant section *after* applying the operator.
No derivative or continuity of any zeroth-order coefficient is used. -/
theorem ZeroRegular.strong (hz : ZeroRegular U 𝒟)
    (hc : ∀ v : E, ∃ Ψ : ↥𝒟, ∀ G, Ψ.val G = v)
    (ha : A ∈ U) (Φ : ↥𝒟) :
    ContinuousAt (fun d : V => Φ.val (fun y => A y + d)) 0 := by
  obtain ⟨Ψ,hΨ⟩ := hc (Φ.val A)
  have h0 : (Φ - Ψ).val A = 0 := by
    change Φ.val A - Ψ.val A = 0
    rw [hΨ,sub_self]
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Submodule.coe_sub,Pi.sub_apply,hΨ,add_zero] using hz A ha (Φ-Ψ) h0

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [CompleteSpace E]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E} {h : ℝ}
  {x y : X} {P Q : X → ℝ} {l : Cov} {B : Surface → Op E} {k : ℂ}

namespace Marks

variable (r : Marks T U F M h)

theorem fixed_strong (hc : T.Coherent U M)
    (hz : ∀ x, ZeroRegular U (r.domain x 0)) (ha : A ∈ U) (x : X)
    (Φ : ↥((r.fixed hc).domain x 0)) :
    ContinuousAt (fun d : V => Φ.val (fun y => A y + d)) 0 := by
  apply ((hz x).fixed T).strong _ ha Φ
  intro v
  exact ⟨((r.fixed hc).acts x 0).constant v,((r.fixed hc).acts x 0).constant_apply v⟩

theorem fixed_weak (hc : T.Coherent U M)
    (hz : ∀ x, ZeroRegular U (r.domain x 0)) : (r.fixed hc).Weak := by
  intro A hA x a μ v w
  exact (continuousAt_const (y := w)).inner
    (r.fixed_strong hc hz hA x ((r.fixed hc).unit x 0 (((r.fixed hc).acts x 0).center a μ v)))

#print axioms zeroRegular_iff
#print axioms ZeroRegular.strong
#print axioms fixed_strong
#print axioms fixed_weak
end Marks
end ADM.Slice.Trivialize
