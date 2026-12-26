import Formal.ClockGroupedOverlap

/-!
Pull back an adjusted measurement. Exact normalization and every
input calibration hold for arbitrary rank of the energy bands.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Reservoir Selection Witness
variable {K : Operator X} {E : I → ℝ} {a : ℝ} (P : Bands K E)
variable {r : Reference Y} (T : Shift (fun i => a * E i) r Z)
variable (s : SymmetricOp K)
include s
theorem calibrated (M : Operator X) (m : ℕ) (u : X → ℂ) :
    mean (meter P T (adjusted P m T.visibility M)) (product u r.state) =
      mean (mixed m T.visibility M) u := by
  rw [attenuation,formula,compressed P s]
  simp only [mixed,mean,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
    dot_add_r,dot_scale_r,dot_self,Complex.add_re,Complex.re_ofReal_mul,
    Complex.ofReal_re,Reservoir.signal,dust]
  ring

theorem normalized_reading {L : Type} [Fintype L] (Q : L → Operator X) (p : POVM Q) :
    POVM (fun k => meter P T (Q k)) := by
  apply induced (fun k => joined (Q k) 0) _ (isometry P T s)
  refine ⟨fun k => free_effect _ (p.1 k),?_⟩
  apply LinearMap.ext
  intro u
  funext z
  simp only [LinearMap.sum_apply,sum_apply,left_op]
  rw [← sum_apply,← LinearMap.sum_apply,p.2]
  rfl

end ClockNetwork.Grouped
