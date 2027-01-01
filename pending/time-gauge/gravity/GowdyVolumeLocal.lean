import GowdyVolumeLocalPacket
import GowdyVolumeLocalEnds

/-! # Intrinsic graph of the signed log-volume generator

The closed first-order equations on admissible pairs characterize
the full self-adjoint generator for every choice of continuous factor.
The result applies without injectivity, separability, or a uniform
bound on the coefficients over all log areas. -/

noncomputable section
namespace ADM.Gowdy.VolumeLocal
open Filter Set MeasureTheory History
open VolumeProp VolumeFlow VolumeTrace VolumeCurrent VolumeChart VolumeUnitary
open VolumeLocalClosed (HasLocal)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
open VolumeBlock (dataOp)

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {A : Model E}
  (G : Factor A F)
  {X Y : Data G}

theorem graph_iff : (X,Y) ∈ (dataOp G).graph ↔ Local G X Y := by
  refine VolumeBlock.identify_band (frame G 0) (Local G) (closed G) ?_ ?_
  · exact fun _ _ _ _ hR hz hw hb hx => test_band G 0 hR hz hw hb hx
  exact fun _ _ h _ _ _ _ hR hz hw hb hx => h.symmetric (test_band G 0 hR hz hw hb hx)

theorem domain_iff : X ∈ (dataOp G).domain ↔ ∃ Y, Local G X Y := by
  rw [LinearPMap.mem_domain_iff]
  exact exists_congr fun _ => graph_iff G

theorem move_iff (c : ℝ) :
    Local G X Y ↔ HasDerivAt (fun t => move G c t X) ((-Complex.I) • Y) c :=
  (graph_iff G).symm.trans (VolumeBlock.move_iff G c)

theorem move_domain (c : ℝ) :
    DifferentiableAt ℝ (fun t => move G c t X) c ↔ ∃ Y, Local G X Y :=
  (VolumeBlock.move_domain G c).symm.trans (domain_iff G)

theorem frame_iff (c : ℝ) (x w : Kin E) :
    Local G (frame G c x) (frame G c w) ↔ TimesK x w := by
  rw [← graph_iff,VolumeBlock.data_eq G c]
  exact VolumeBlock.mapped_iff (frame G c)

variable {G}

theorem Local.unique {Z : Data G} (h : Local G X Y) (h' : Local G X Z) : Y = Z := by
  have he := ((move_iff G 0).mp h).unique ((move_iff G 0).mp h')
  exact (smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero)) he

#print axioms graph_iff
#print axioms domain_iff
#print axioms move_iff
#print axioms move_domain
#print axioms frame_iff
#print axioms Local.unique

end ADM.Gowdy.VolumeLocal
