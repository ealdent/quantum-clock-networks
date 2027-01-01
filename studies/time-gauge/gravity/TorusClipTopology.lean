import TorusClipPack

/-! # Pointwise continuity on bounded boxes implies norm continuity after weakening -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}

abbrev Checked := TorusModuli.Hom × (Index → ℝ)
def entries (x : State) : ℝ × Checked × Checked :=
  (x.1,(x.2.1.1,fun i => x.2.1.2 i),(x.2.2.1,fun i => x.2.2.2 i))

theorem entries_continuous : Continuous entries := by
  have h : Continuous (fun x : Sequence => fun i => x i) :=
    continuous_pi fun i => (BoundedContinuousFunction.evalCLM ℝ i).continuous
  exact continuous_fst.prodMk
    ((continuous_snd.fst.fst.prodMk (h.comp continuous_snd.fst.snd)).prodMk
      (continuous_snd.snd.fst.prodMk (h.comp continuous_snd.snd.snd)))

theorem entries_injective : Function.Injective entries := by
  intro x y h
  simp only [entries,Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext (Prod.ext h.2.1.1
    (BoundedContinuousFunction.ext (congrFun h.2.1.2)))
    (Prod.ext h.2.2.1 (BoundedContinuousFunction.ext (congrFun h.2.2.2))))

theorem norm_continuous {X : Type} [TopologicalSpace X] {f : X → State}
    (hf : ∀ y, f y ∈ compactSet s a) (h : Continuous (fun y => entries (f y))) :
    Continuous f := by
  haveI : CompactSpace (compactSet s a) := isCompact_iff_compactSpace.mp (compact s a)
  have hi := (entries_continuous.comp
    (continuous_subtype_val (p:=(· ∈ compactSet s a)))).isClosedEmbedding
    (entries_injective.comp Subtype.val_injective)
  have hc : Continuous (fun y => (⟨f y,hf y⟩ : compactSet s a)) :=
    hi.isEmbedding.continuous_iff.mpr h
  exact continuous_subtype_val.comp hc

#print axioms norm_continuous

end ADM.Quantum.TorusAtlas.Clip
