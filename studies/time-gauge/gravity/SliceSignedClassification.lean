import SliceSignedThree

/-! # Exact classification on joint metric and normal fibers without a sign assumption -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Signed
open Endpoint (Mean q halfSq)
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
open Cone ContinuousMeter Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : Ω → Frame} {D : Readout Ω E} {z : Jet}
  (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω)

theorem graph_constant (i : (ℝ × ℝ) →L[ℝ] Cov) (hi : Function.Injective i)
    (x : ℝ × ℝ) {ξ η : Ω}
    (he : ((F ξ).g z.1,(F ξ).n z) = ((F η).g z.1,(F η).n z)) :
    (graph H hz ξ₀ i hi).d x ξ = (graph H hz ξ₀ i hi).d x η := by
  obtain ⟨hg,hn⟩ := Prod.mk.inj he
  have hu := Endpoint.up_of_metric (hz ξ) (hz η) hg
  simp only [Plane.d_apply,Plane.Q_apply,graph_c,graph_r,graph_M,hu,hn]

theorem sharp_commute {f g : C(Ω,ℝ)} (hf : f ∈ D.sharp) (hg : g ∈ D.sharp) :
    Commute (D.avg f) (D.avg g) := by
  change D.avg f * D.avg g = D.avg g * D.avg f
  rw [← D.mem_sharp.mp hf,← D.mem_sharp.mp hg,mul_comm]

theorem tests_iff :
    Tests D H hz ξ₀ ↔ ∀ f : C(Ω,ℝ), (∀ ξ η, ((F ξ).g z.1,(F ξ).n z) =
      ((F η).g z.1,(F η).n z) → f ξ = f η) → f ∈ D.sharp := by
  refine ⟨sharp_of_tests H hz ξ₀,?_⟩
  intro h i j hij
  refine ⟨↑D.sharp,fun _ hf _ hg => sharp_commute hf hg,?_⟩
  let k := axes i j
  have hi := axes_inj hij.ne
  filter_upwards [graph_rows H hz ξ₀ k hi] with x s
  have hd := h _ fun _ _ he => graph_constant H hz ξ₀ k hi x he
  refine ⟨hd,?_⟩
  intro v w Y W hY hW
  exact ((D.mem_sharp.mp hd Y).symm.trans (congrArg D.avg (s.mul hY hW)))

theorem tests_iff_top
    (hi : Function.Injective fun ξ => ((F ξ).g z.1,(F ξ).n z)) :
    Tests D H hz ξ₀ ↔ D.sharp = ⊤ := by
  rw [tests_iff H hz ξ₀]
  exact ⟨fun ht => top_unique (fun f _ => ht f fun _ _ he => congrArg f (hi he)),
    fun ht _ _ => by rw [ht]; trivial⟩
#print axioms graph_constant
#print axioms sharp_commute
#print axioms tests_iff
#print axioms tests_iff_top

end Signed

end ADM.Slice
