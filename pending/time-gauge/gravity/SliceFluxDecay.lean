import SliceFluxEvolution

/-! # Rapid decay of the extracted amplitudes at any smooth spacelike graph -/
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
theorem shift_twice (T : R) (m : Label) (r : ℝ) :
    datum T m (r-π/2-π/2) = -datum T m r := by
  have hc (w : ℝ) (p : Lattice) :
      C T w p (r-π/2-π/2) = -C T w p r := by
    apply eval_ext
    intro x
    rw [map_neg,C_eval,C_eval,arg,arg,show r-π/2-π/2 = r-π by ring,
      ← add_sub_assoc,Real.cos_sub_pi]
  rw [datum,hc,datum]
  apply Prod.ext <;> funext i j <;> simp [times,field]

theorem second (h : Spacelike T) (i : Index) (F : Data) :
    coefficient T i (evolve h (evolve h F)) =
      -(freq i.1.val.1 ^ 2) * coefficient T i F := by
  simp only [coefficient,LinearMap.smul_apply,test_apply,smul_eq_mul,wave,
    evolve_flux h,shift_twice]
  rw [flux_sym T F,← test_apply,map_neg,test_apply,flux_sym T _ F]
  ring

/-- Every polynomial frequency weight is allowed. -/
theorem rapid (h : Spacelike T) (F : Data) (n : ℕ) :
    Summable (fun i : Index => freq i.1.val.1 ^ (4*n) * (coefficient T i F)^2) := by
  induction n generalizing F with
  | zero => simpa using square_sum h F
  | succ n ih =>
    refine (ih (evolve h (evolve h F))).congr fun i => ?_
    rw [second, Nat.mul_succ,pow_add]
    ring

#print axioms shift_twice
#print axioms second
#print axioms rapid

end ADM.Slice.GraphFlux
