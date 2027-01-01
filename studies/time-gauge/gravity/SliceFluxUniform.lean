import SliceFluxSmoothInverse

/-! # Uniform bounds for varying smooth tests on moving graphs -/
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
variable {F G : ℝ → Data}

theorem Smooth.dot_op (h : Smooth F) (k : Smooth G) :
    Regular (fun s => dot (F s) (G s)) := by
  have he (A B : ℝ → Tensor R) (ha : ∀ j l, Regular fun s => A s j l)
      (hb : ∀ j l, Regular fun s => B s j l) :
      Regular (fun s => pair (A s) (B s)) := by
    unfold pair
    apply Regular.sum
    intro j
    apply Regular.sum
    intro l
    exact (ha j l).mul (hb j l)
  exact (he (fun s => (F s).1) (fun s => (G s).1) h.1 k.1).add
    (he (fun s => (F s).2) (fun s => (G s).2) h.2 k.2)

theorem Smooth.energy (hf : Smooth F) (T N : R) :
    ContinuousAt (fun s : ℝ => flux (T+s • N) (F s) (F s)) 0 := by
  let v := fun s : ℝ => normal (T+s • N)
  have hv : ∀ j, Regular (fun s => v s j) := fun j => (Regular.line T N).spatial j
  simp only [flux,density_gate,gate_apply,sub_eq_add_neg]
  exact ((hf.add (hf.pencil_op v hv).neg).dot_op hf).mean

def advance (U : R) (F : Data) := inverseAt U (-curlOp F)

theorem advance_eq (h : Spacelike T) (A : Data) : advance T A = evolve h A := by
  rw [advance,inverseAt_eq h,evolve]

theorem Smooth.advance_op (hf : Smooth F) (h : Spacelike T) (N : R) :
    Smooth (fun s => advance (T+s • N) (F s)) :=
  hf.curl.neg.inverse h N

theorem Smooth.base_bound (hf : Smooth F) (h : Spacelike T) (N : R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in 𝓝 0, ∀ i,
      |coefficient (T+s • N) i (F s)| ≤ C := by
  let g := fun s : ℝ => flux (T+s • N) (F s) (F s)
  refine ⟨|g 0|+2,by positivity,?_⟩
  have hu : ∀ᶠ s in 𝓝 0, g s < |g 0|+2 := (hf.energy T N).eventually
    (gt_mem_nhds ((le_abs_self (g 0)).trans_lt (lt_add_of_pos_right _ zero_lt_two)))
  filter_upwards [h.line N,hu] with s hs he
  intro i
  have hl : 2 * (coefficient (T+s • N) i (F s))^2 ≤ g s := by
    simpa only [Finset.sum_singleton] using bessel hs {i} (F s)
  nlinarith only [hl,he,abs_nonneg (g 0),sq_abs (coefficient (T+s • N) i (F s)),
    sq_nonneg (|coefficient (T+s • N) i (F s)|-1)]

#print axioms Smooth.dot_op
#print axioms Smooth.energy
#print axioms advance_eq
#print axioms Smooth.advance_op
#print axioms Smooth.base_bound

end ADM.Slice.GraphFlux
