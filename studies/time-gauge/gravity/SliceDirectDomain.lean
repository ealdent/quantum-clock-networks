import SliceDirectPlot
import SliceDescent

/-! # One invariant family of sections with arbitrary square-integrable coefficients -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Direct
open Family MeasureTheory Pair
open scoped BoundedContinuousFunction Classical

variable {b : Bundle} {S : Finset X} {T : ℝ → Surface → ℂ}
 {N M : X → ℝ} {B C : X → X} {a h : ℝ} {x : X} {A : Surface}

/-- All histories have the same base surface. Sample a scalar test before
multiplying it by an arbitrary packet. -/
def Symbolic.tensor (ht : Symbolic b S T) (ψ : Shift.H) : Sections b.patch S :=
  fun r => ψ r • (⟨T (b.p r),ht.test _ (b.inside r)⟩ : ↥(domain b.patch S ℂ))

def atoms (b : Bundle) (S : Finset X) : Set (Sections b.patch S) :=
  {z | ∃ (T : ℝ → Surface → ℂ) (ht : Symbolic b S T) (ψ : Shift.H), z = ht.tensor ψ}

def bundleCore (b : Bundle) (S : Finset X) : Core b.patch S where
  D := Submodule.span ℂ (atoms b S)
  mem z hz := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨T,ht,ψ,rfl⟩ := hz
      have hp := pure_mem (fun r => T (b.p r)) ht.continuous ht.bounded ψ
      simp_rw [mul_comm _ (ψ _)] at hp
      exact hp
    | zero => exact raw.zero_mem
    | add _ _ _ _ hv hw => exact raw.add_mem hv hw
    | smul c _ _ hv => exact raw.smul_mem c hv

theorem Symbolic.in_core (ht : Symbolic b S T) (ψ : Shift.H) :
    ht.tensor ψ ∈ (bundleCore b S).D :=
  Submodule.subset_span (show ht.tensor ψ ∈ atoms b S from ⟨T,ht,ψ,rfl⟩)

/-- Test invariance on pure tensors. -/
theorem stays {L : Fields b.patch S}
    (hl : ∀ (T : ℝ → Surface → ℂ) (ht : Symbolic b S T) (ψ : Shift.H),
      (fun r => L r (ht.tensor ψ r)) ∈ (bundleCore b S).D) :
    L ∈ (bundleCore b S).algebra := by
  apply (bundleCore b S).mem_algebra.mpr
  intro z hz
  change z ∈ Submodule.span ℂ (atoms b S) at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨T,ht,ψ,rfl⟩ := hz
    exact hl T ht ψ
  | zero =>
    simp only [Pi.zero_apply,map_zero]
    exact (bundleCore b S).D.zero_mem
  | add _ _ _ _ hv hw =>
    simp only [Pi.add_apply,map_add]
    exact (bundleCore b S).D.add_mem hv hw
  | smul c _ _ hv =>
    simp only [Pi.smul_apply,map_smul]
    exact (bundleCore b S).D.smul_mem c hv

abbrev full (b : Bundle) (S : Finset X) := (bundleCore b S).space

theorem full_const (b : Bundle) (S : Finset X) (ψ : Shift.H) :
    (fun _ => ψ) ∈ full b S := by
  let ht := Symbolic.const b S 1
  let z : ↥(bundleCore b S).D := ⟨ht.tensor ψ,ht.in_core ψ⟩
  refine ⟨z,?_⟩
  funext A
  apply Lp.ext
  filter_upwards [(bundleCore b S).rep_ae z A] with r hr
  change ((bundleCore b S).rep z).val A r = ψ r
  exact hr.trans (mul_one _)

#print axioms Symbolic.in_core
#print axioms stays
#print axioms full_const

end Direct

end ADM.Slice
