import SliceAdmissibleMean
import SliceSymbolMetric

/-! # The same integrated shape in the deformation test and in the quantized symbol -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalAction
open ContinuousMeter Lorentz Torus
variable {Ω : Type} [TopologicalSpace Ω] {F : Ω → Frame} {t : ℝ}
  (H : SmoothFamily F) (hp : Periodic F spatial) (hc : ∀ x, jet (horizontal t) x ∈ Multi.common F)
open TorusSpace Quantum.TorusAtlas.Homogeneous

theorem tensor_block (ξ : Ω) :
    SymbolMetric.block (F ξ).g t = Quantum.atPoint (spatialTensor H hp hc ξ) := by
  funext x
  ext i k
  have h (l : I) : tiltAxis (some l) = (0,axis l) := by
    rw [tiltAxis]
    exact Prod.ext rfl (by funext j; simp [axis,Pi.single_apply,eq_comm])
  change (F ξ).g (t,x) (tiltAxis (some i)) (tiltAxis (some k)) =
    eval x (spatialTensor H hp hc ξ i k)
  rw [h,h,tensor_entry]

theorem scaled_read (a : ℝ) (j : Fin 5) (ξ : Ω) :
    scaled H hp hc a j ξ = a⁻¹ * SymbolMetric.read j (F ξ).g t := by
  rw [SymbolMetric.read,tensor_block H hp hc,SymbolMetric.averageBlock_eq,
    SymbolMetric.averageBlock_eq]
  rfl

variable {S : Set Surface} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [CompactSpace Ω] {D : Readout Ω E}

theorem Sharp.scaled_mem (hs : Sharp S F D) (hm : Mobile S)
    (ht : horizontal t ∈ S) (a : ℝ) (j : Fin 5) : scaled H hp hc a j ∈ D.sharp := by
  apply hs
  intro ξ η he
  rw [scaled_read,scaled_read,SymbolMetric.read,SymbolMetric.read]
  have hg : SymbolMetric.block (F ξ).g t = SymbolMetric.block (F η).g t := by
    funext x
    unfold SymbolMetric.block
    rw [show (F ξ).g (t,x) = (F η).g (t,x) from (Prod.mk.inj (he.all hm _ ht x)).1]
  rw [hg]

theorem Sharp.commutes (hs : Sharp S F D) (hm : Mobile S)
    (ht : horizontal t ∈ S) (a : ℝ) (j : Fin 5) (f : C(Ω,ℝ)) :
    Commute (D.avg (scaled H hp hc a j)) (D.avg f) :=
  D.commute (D.mem_sharp_iff.mp (hs.scaled_mem H hp hc hm ht a j)) f
#print axioms tensor_block
#print axioms scaled_read
#print axioms Sharp.scaled_mem
#print axioms Sharp.commutes

end LocalAction

end ADM.Slice
