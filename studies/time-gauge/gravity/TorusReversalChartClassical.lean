import TorusComplementChart

/-! # Momentum reversal of the nonlinear projected chart -/
noncomputable section
namespace ADM.Quantum.Reversal
open TorusSpace Wheeler TorusAtlas
open LatticeLift
open LatticeChart (scalarEq vectorEq)
open TorusAtlas.Complementary (Reads actual_reads actual_small chart_unique)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000

/-- Reverse the free momenta at fixed scale and position. -/
def reverseState (d : TorusAtlas.State) : TorusAtlas.State := (d.1,d.2.1,-d.2.2)

private theorem scalar_reverse (z : Q) (b : ℝ) (P : Tensor R) :
    scalarEq z (-b) (-P) = -scalarEq z b P := by
  rw [scalarEq,scalarEq,← neg_one_smul ℝ P,pair_rate,kin_scale_left,kin_scale_right,
    neg_one_smul,neg_one_smul,neg_one_smul,neg_neg,neg_smul,neg_sub_neg,neg_sub]

private theorem vector_reverse (z : Q) (P : Tensor R) (j : I) :
    vectorEq z (-P) j = -vectorEq z P j := by
  rw [vectorEq,vectorEq,← neg_one_smul ℝ P,flux_scale_right,neg_one_smul,
    LatticeExact.center,LatticeExact.center,map_neg,neg_smul (avg _),
    neg_sub_neg,← neg_sub,smul_neg]

private theorem reads_reverse {d : TorusAtlas.State} {P : Tensor R} (h : Reads d P) :
    Reads (reverseState d) (-P) := by
  constructor
  · intro i
    rw [← neg_one_smul ℝ P,pair_rate,neg_one_smul,map_neg,h.1]
    exact (mul_neg _ _).symm
  intro i
  rw [← neg_one_smul ℝ P,pair_rate,neg_one_smul,map_neg,h.2]
  change -(_ * (LatticeAtlas.envelope i * d.2.2.2 i)) =
    _ * (LatticeAtlas.envelope i * -d.2.2.2 i)
  rw [mul_neg,mul_neg]
  rfl

variable {s c : ℝ} {u : Atlas s c} {v : Atlas s (-c)} {d : TorusAtlas.State}

theorem core_reverse (hu : Ball s u.t d) (hv : Ball s v.t (reverseState d)) :
    v.core (reverseState d) = u.core d := by
  apply Subtype.ext
  rw [← data_eq (v.core _),← data_eq (u.core _),v.phi,u.phi,v.metric,u.metric,
    v.X_eq hv,u.X_eq hu]
  rfl

/-- The projected constraints suffice, even for nonzero translation charge. -/
theorem momentum_reverse (hu : Ball s u.t d) (hv : Ball s v.t (reverseState d)) :
    v.P (reverseState d) = -u.P d := by
  symm
  refine chart_unique hv (fun i j => congrArg Neg.neg (u.sym d i j))
    (reads_reverse (actual_reads hu)) ?_ ?_ ?_
  · simpa only [Complementary.Small,reverseState,div_neg,neg_mul,neg_smul,smul_neg,neg_neg]
      using actual_small hu
  · rw [core_reverse hu hv,div_neg,neg_mul,scalar_reverse,reverseState,u.scalar hu,neg_zero]
  · intro j
    rw [core_reverse hu hv,vector_reverse,u.vector hu,neg_zero]

/-- The two sign changes in the scale law leave the reduced energy invariant. -/
theorem hamiltonian_reverse (hu : Ball s u.t d) (hv : Ball s v.t (reverseState d)) :
    v.H (reverseState d) = u.H d := by
  have hq : v.q (reverseState d) = u.q d := by
    rw [v.decoded_metric hv,u.decoded_metric hu]
    rfl
  rw [v.scale_law,u.scale_law,Atlas.scaleMomentum,Atlas.scaleMomentum,
    momentum_reverse hu hv,hq,← neg_one_smul ℝ (u.P d),rate_pair,neg_one_smul,map_neg,
    HJ.Flow.hubble,HJ.Flow.hubble]
  ring

#print axioms core_reverse
#print axioms momentum_reverse
#print axioms hamiltonian_reverse
end ADM.Quantum.Reversal
