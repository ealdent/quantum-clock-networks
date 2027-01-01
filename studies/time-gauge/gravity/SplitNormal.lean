import SplitNormalExternal
import SplitNormalCarrier

/-! # No nonzero polynomial input has a bounded column for a nonzero lapse -/
noncomputable section
namespace ADM.SplitWick.Domain
open TorusSpace Wave
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

/-- Decay of all escaping tenth moments detects the zero field. -/
theorem Vanishes.eq_zero {f : R} (h : Vanishes f) : f = 0 := by
  apply hartley_complete
  intro k
  obtain ⟨a,b,ha,hb,hga,hgb,hsq⟩ := carrier_pair k
  exact h.pair (wave k) a b ha hb hga hgb hsq

/-- This obstruction only needs the external symbols on finite wave spans. -/
theorem no_normal_column {f : R} {B : NormalForm} {v : States}
    (hB : Encodes Cube.scale (normalData f) B) (hf : f ≠ 0) (hv : v ≠ 0) :
    ¬ BoundedColumn B v := by
  intro hb
  exact hf (Vanishes.eq_zero fun _ hu => tenth_decay hB hv hb hu)

#print axioms Vanishes.eq_zero
#print axioms no_normal_column
end ADM.SplitWick.Domain

namespace ADM.Split.W
open TorusSpace SplitWick SplitADM

/-- For the actual limiting normal form, no nonzero finite polynomial state
has a column bounded in the Gram norm when the smooth lapse is nonzero. -/
theorem normal_unbounded {f : R} {v : Domain.States} (hf : f ≠ 0) (hv : v ≠ 0) :
    ¬ Wave.BoundedColumn (form (normal f)) v :=
  Domain.no_normal_column (Domain.encodes_normal f) hf hv

#print axioms normal_unbounded
end ADM.Split.W
