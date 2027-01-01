import SliceContinuousActsSetting

/-! # Six continuum brackets characterize sharp readings of the spatial geometry -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace ContinuousMeter
open Pair
open Sample.Binary (site inclined inclined_jet inclined_good inclined_origin)
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {D : Readout Ω E} {F : Ω → Frame}
  {A U : Surface} {Z z : Jet} {e : V} {l : Cov} {r : Tilt Ω}
  {h : ℝ} {B : Surface → Op E} {𝒟 : Submodule ℂ (Surface → E)}
  {K L R : Module.End ℂ ↥𝒟} {μ : V →L[ℝ] ℝ} {v : E}


open Cone
variable (s : ∀ l : Cov, Setting F z e l)
  {P Q : Cov → Module.End ℂ ↥𝒟}
  (α : ∀ l, Acts F D l h B 𝒟 K (P l) (Q l))

/-- Six lapse pairs. Each is evaluated on one specified surface with one
specified ambient reading, for all input quantum vectors. -/
def SixTests : Prop :=
  ∀ i j : Fin 3, i ≤ j → ∀ v : E,
    (s (ray i j)).residual (α (ray i j)) v = 0

theorem six_tests_iff (H : SmoothFamily F) (hh : h ≠ 0) :
    SixTests s α ↔ D.SixSharp F z := by
  constructor
  · intro ht
    refine ⟨(s (ray 0 0)).real.base,?_⟩
    intro i j hij
    exact ⟨(s (ray i j)).r.m,
      ((s (ray i j)).exact_iff (α _) H hh).mp (ht i j hij),(s (ray i j)).real.initial⟩
  · intro hq i j hij
    apply ((s (ray i j)).exact_iff (α _) H hh).mpr
    obtain ⟨m,hm,he⟩ := hq.2 i j hij
    have hv : (s (ray i j)).r.m = m := ContinuousMap.ext fun ξ =>
      ((s (ray i j)).real.initial ξ).trans (he ξ).symm
    rw [hv]
    exact hm

theorem six_tests_geometry (H : SmoothFamily F) (hh : h ≠ 0) :
    SixTests s α ↔ ∀ f : C(Ω,ℝ),
      (∀ ξ η, Lorentz.induced (F ξ).g z = Lorentz.induced (F η).g z → f ξ = f η) →
      f ∈ D.sharp := by
  rw [six_tests_iff s α H hh]
  constructor
  · exact fun hq _ hf => D.sharp_of_six hq hf
  · intro hp
    have hz := (s (ray 0 0)).real.base
    refine ⟨hz,fun i j hij => ⟨(s (ray i j)).r.m,?_,(s (ray i j)).real.initial⟩⟩
    apply hp
    intro ξ η he
    rw [(s (ray i j)).real.initial,(s (ray i j)).real.initial]
    exact (induced_iff_six (hz ξ) (hz η)).mp he i j hij

theorem six_tests_separating (H : SmoothFamily F) (hh : h ≠ 0)
    (hi : Function.Injective (fun ξ => Lorentz.induced (F ξ).g z)) :
    SixTests s α ↔ D.sharp = ⊤ := by
  constructor
  · exact fun ht => D.sharp_eq_top_of_six ((six_tests_iff s α H hh).mp ht) hi
  · intro hd
    apply (six_tests_geometry s α H hh).mpr
    intro f _
    simp [hd]
#print axioms six_tests_iff
#print axioms six_tests_geometry
#print axioms six_tests_separating

end ContinuousMeter

end ADM.Slice
