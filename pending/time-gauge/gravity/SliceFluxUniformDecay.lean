import SliceFluxUniform
import SliceFluxDeformTransport

/-! # Uniform rapid decay for the lapse-dependent detector velocity -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
variable {F : ℝ → Data}

theorem Smooth.uniform_decay (hf : Smooth F) (h : Spacelike T) (N : R) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in 𝓝 0, ∀ i,
      ν i ^ (2*n) * |coefficient (T+s • N) i (F s)| ≤ C := by
  induction n generalizing F with
  | zero => simpa only [mul_zero,pow_zero,one_mul] using hf.base_bound h N
  | succ n ih =>
    obtain ⟨C,hc,hu⟩ := ih ((hf.advance_op h N).advance_op h N)
    refine ⟨C,hc,?_⟩
    filter_upwards [h.line N,hu] with s hs he
    intro i
    specialize he i
    simp only [advance_eq hs,second,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (freq i.1.val.1))] at he
    rw [Nat.mul_succ,pow_add,mul_assoc]
    exact he

theorem rate_smooth (h : Spacelike T) (M N : R) (A : Data) :
    Smooth (fun s : ℝ => rate (T+s • M) N A) :=
  ((Smooth.fixed A).advance_op h M).smul (Regular.fixed N)

#print axioms Smooth.uniform_decay
#print axioms rate_smooth

end ADM.Slice.GraphFlux
