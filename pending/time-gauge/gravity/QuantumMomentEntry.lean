import QuantumMomentNumber
import TorusQuantumSelection
import LatticeChartFlowNoether

/-! # Direct coherent quantization of the residual torus moment map -/
noncomputable section
namespace ADM.Quantum.TorusQuantum
open TorusSpace Wheeler Bargmann
open LatticeCharge (Site)
open scoped ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 990000

variable {S : Finset Site} (b : ScaleTT.Frame) (ρ : Width)

/-- The sign comes from the minus on the real difference in the second
momentum quadrature. The reciprocal widths cancel at each site. -/
theorem circular_angular (z : ScaleTT.Mode S → ℂ) (i : ↥S) :
    b.q z i 0 * b.p z i 1 - b.q z i 1 * b.p z i 0 =
      -b.hbar * (Complex.normSq (z (i,true)) - Complex.normSq (z (i,false))) := by
  have hw := b.pos i.val
  simp [ScaleTT.Frame.q, ScaleTT.Frame.p, ScaleTT.Frame.hbar, Complex.normSq_apply]
  field_simp
  ring

/-- The five shear coordinates have zero coefficient. The identity is
global on the phase space and does not require a chart witness. -/
theorem moment_decode (z : Phase (Mode S)) (j : I) :
    TorusModuli.moment (decode b ρ S z) j =
      -b.hbar * ∑ i : Mode S, component j i * Complex.normSq (z.2 i) := by
  rw [TorusModuli.moment, decode_waves, LatticeChart.moment_coord_sum,
    Fintype.sum_sum_type]
  simp only [component, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let w : ScaleTT.Mode S → ℂ := fun k => z.2 (.inr k)
  change (i.val.1.val j : ℝ) * (b.q w i 0 * b.p w i 1 - b.q w i 1 * b.p w i 0) = _
  rw [circular_angular, Fintype.sum_bool]
  simp only [ScaleTT.component, Bool.false_eq_true, ↓reduceIte, w]
  ring

/-- Apply the Hamiltonian's coherent prescription to the classical residual
constraint itself, with the full shear and wave radial factor. -/
def momentKernel (j : I) (z : Phase (Mode S)) : ℂ :=
  ↑(Real.exp (radial z) * TorusModuli.moment (decode b ρ S z) j)

theorem momentKernel_eq (S : Finset Site) (j : I) :
    momentKernel (S := S) b ρ j =
      fun z => ((-b.hbar : ℝ) : ℂ) * coherentNumber (component j) z := by
  funext z
  rw [momentKernel, moment_decode, coherentNumber, radial, ← Complex.ofReal_mul, mul_left_comm]

theorem momentKernel_smooth (S : Finset Site) (j : I) :
    ContDiff ℝ ∞ (momentKernel (S := S) b ρ j) := by
  rw [momentKernel_eq]
  exact contDiff_const.mul (coherentNumber_smooth _)

/-- Outgoing and incoming occupations are arbitrary, including nonneutral
ones. The normalized diagonal is minus ℏ times the signed lattice momentum. -/
theorem entry_moment (j : I) (r : ℝ) (μ ν : Occ S) :
    entry (momentKernel b ρ j) r μ ν =
      if μ = ν then ((-b.hbar * momentum μ j : ℝ) : ℂ) else 0 := by
  rw [momentKernel_eq, entry, jet_const_mul _ _ (coherentNumber_smooth _).contDiffAt,
    mul_div_assoc, ← entry, entry_coherentNumber]
  split <;> simp [momentum]

/-- A diagonal entry can itself vanish, for instance for a neutral occupation. -/
theorem entry_moment_ne_zero_iff (j : I) (r : ℝ) (μ ν : Occ S) :
    entry (momentKernel b ρ j) r μ ν ≠ 0 ↔ μ = ν ∧ momentum μ j ≠ 0 := by
  rw [entry_moment]
  by_cases h : μ = ν <;> simp [h, b.hbar_pos.ne']

#print axioms circular_angular
#print axioms moment_decode
#print axioms momentKernel_eq
#print axioms momentKernel_smooth
#print axioms entry_moment
#print axioms entry_moment_ne_zero_iff
end ADM.Quantum.TorusQuantum
