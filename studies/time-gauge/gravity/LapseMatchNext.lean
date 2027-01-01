import LapseMatchNextChannels
import LapseMatchNextWitness

/-! # What first readings leave undetermined

See LapseMatchNext.md for the operator construction, the scope of the
formal verification and a disjoint test which excludes the construction.
-/
noncomputable section
namespace ADM.LapseShell.Dual.Split
open Filter Set Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A : Ω → R →ₗ[ℝ] ℝ}
  {l m : R} {d : Cap.Density Ω} {κ : ℝ}

theorem mixed_response (h : One.Readout u A) (hs : One.Sym u l) (p : R) (y : u.D) :
    u.mixed l p y = -2 * realPair (u.velocity l p) y.val := by
  rw [Study.mixed,flip y.val,flip (u.F p y.val),← hs,
    ← One.row_move (h.action p y.val) (h.action p (u.H l u.ψ))]
  simp only [Study.velocity,Study.base,realPair,inner_sub_left,Complex.sub_re]
  ring

/-- Even with scalar multiplicity, every purely imaginary defect is
invisible to all real mixed tests in the given domain. -/
theorem imaginary {v : Study R (Torus.State μ ℂ)} (h : One.Readout v A)
    (sl : One.Sym v l) (sm : One.Sym v m) {p q : R}
    (hd : ∀ᵐ z ∂μ, ((v.velocity m p - v.velocity l q) z).re = 0)
    (y : v.D) (hy : ∀ᵐ z ∂μ, (y.val z).im = 0) :
    v.mixed m p y = v.mixed l q y := by
  have hz : realPair (v.velocity m p - v.velocity l q) y.val = 0 := by
    rw [← One.row_mean]
    apply integral_eq_zero_of_ae
    filter_upwards [hd,hy] with z h₁ h₂
    change (y.val z * conj ((v.velocity m p - v.velocity l q) z)).re = 0
    rw [Complex.mul_re,Complex.conj_re,h₁,h₂,mul_zero,zero_mul,sub_zero]
  rw [mixed_response h sm,mixed_response h sl]
  simp only [realPair,inner_sub_left,Complex.sub_re,sub_eq_zero] at hz
  exact congrArg (-2 * ·) hz

namespace Example
open Single
variable {e : Cap.Ensemble Ω} {a β γ B : ℝ}

/-- These data pass both first-reading tests for all smooth lapses but
fail the indicated operator-locality test already on one first reading. -/
theorem boundary (c : Channels u e κ β γ B) (h : One.Readout u e.A)
    (hw : ∀ᵐ z ∂μ, Wave (e.A z) a) (hx : u.ψ.val ≠ 0) (hk : κ ≠ 0) :
    (∀ n, Contact u e.volume n κ ∧ Rows u n) ∧
    (∀ n r, Spatial u n r e.A (e.D n r) β) ∧
    lamp * remote = 0 ∧ u.F remote (centered u 1 a).val = 0 ∧
      u.F remote (u.H lamp (centered u 1 a)) ≠ 0 :=
  ⟨fun n => ⟨c.contact h n,c.symmetric n⟩,c.spatial,
    obstruction h hw hx (c.symmetric lamp) (c.contact h lamp) hk⟩

end Example

#print axioms mixed_response
#print axioms imaginary
#print axioms finite_rise
#print axioms retained_square
#print axioms necessary
#print axioms metric
#print axioms disjoint_cost
#print axioms Single.obstruction
#print axioms Example.boundary

end ADM.LapseShell.Dual.Split
