import DeSitterWickStrong

/-! # The physical position action on a general occupation vector -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)

open Weyl Operator
open Triad (Side)

open Product (fill slot)
variable (e : Catalog) (c t : ℝ) (i : ℕ) (b : Side)

theorem fill_gain (q up : Bool) (w : Pattern) :
    fill (word w) i (Circular.state (gain q up (w i))) = word (jump i q up w) := by
  apply Subtype.ext
  funext l
  by_cases h : l = i
  · simp [fill,word,h]
  · simp only [fill,word,if_neg h,jump_away h]

theorem modulated (w : Pattern) (h : ℝ) :
    Triad.modulationAt e c t i b h (prepare e c t (vector w)) =
      prepare e c t (slot (word w) i
        (displace b (Triad.Q c (k e i) t) (Triad.P c (k e i) t) h (Circular.state (w i)))) := by
  apply (prepare e c t).symm.injective
  rw [Triad.modulationAt,inverse_covariant,Triad.transfer_pick,
    LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply,
    vector,← Product.slot_self (word w) i,Physical.Local,Product.site_slot]
  rfl

def read (w : Pattern) : Space :=
  ∑ q : Bool, ∑ up : Bool, singleFactor b (Triad.amp c (k e i) t) q up (w i) •
    prepare e c t (vector (jump i q up w))

theorem read_graph (w : Pattern) :
    (prepare e c t (vector w),read e c t i b w) ∈ (Triad.position e c t i b).graph := by
  rw [Triad.position_iff]
  let A := (prepare e c t).toContinuousLinearEquiv.toContinuousLinearMap.comp (slot (word w) i)
  have h := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (local_strong b (Triad.Q c (k e i) t) (Triad.P c (k e i) t) (w i))
  change HasDerivAt (A ∘ _) (A (Complex.I • _)) 0 at h
  have he : A (single b (Triad.amp c (k e i) t) (w i)) = read e c t i b w := by
    simp only [single,map_sum,map_smul,read,A,ContinuousLinearMap.comp_apply,Product.slot_apply,
      fill_gain,vector]
    rfl
  rw [map_smul] at h
  rw [← he]
  exact h.congr_of_eventuallyEq (Eventually.of_forall (modulated e c t i b w))

#print axioms modulated
#print axioms read_graph
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
