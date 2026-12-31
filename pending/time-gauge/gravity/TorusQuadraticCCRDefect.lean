import TorusQuadraticCCRBlock

/-! # The exact cutoff defect and its adjoint vanish below the boundary -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (Fock basis basis_left basis_right)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap raised)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c t a : ℝ} {x : Space} {n N : ℕ} {A : Finset Site} {i : Site}

/-- Difference between the cutoff commutator and the ideal negative ladder
combination, on the full countable-mode Fock space. -/
def defect (s c : ℝ) (A : Finset Site) (i : Site) (b : Bool) (N : ℕ) (t : ℝ) :
    Space →L[ℂ] Space :=
  core s c A N t * annihilation (.inr (i,b)) N -
    annihilation (.inr (i,b)) N * core s c A N t +
    ((Pair.A (Pair.gain s c i) t : ℂ) • annihilation (.inr (i,b)) N +
      (Pair.B (Pair.gain s c i) t : ℂ) • creation (.inr (i,!b)) N 0)

theorem defect_apply (s c : ℝ) (A : Finset Site) (i : Site) (b : Bool)
    (N : ℕ) (t : ℝ) (x : Space) :
    defect s c A i b N t x =
      core s c A N t (annihilation (.inr (i,b)) N x) -
      annihilation (.inr (i,b)) N (core s c A N t x) +
      ((Pair.A (Pair.gain s c i) t : ℂ) • annihilation (.inr (i,b)) N x +
       (Pair.B (Pair.gain s c i) t : ℂ) • creation (.inr (i,!b)) N 0 x) := rfl

theorem defect_adjoint_apply (s c : ℝ) (A : Finset Site) (i : Site) (b : Bool)
    (N : ℕ) (t : ℝ) (x : Space) :
    (defect s c A i b N t).adjoint x =
      -(core s c A N t (creation (.inr (i,b)) N 0 x) -
      creation (.inr (i,b)) N 0 (core s c A N t x)) +
      ((Pair.A (Pair.gain s c i) t : ℂ) • creation (.inr (i,b)) N 0 x +
       (Pair.B (Pair.gain s c i) t : ℂ) • annihilation (.inr (i,!b)) N x) := by
  simp only [defect,map_add,map_sub,CCR.adjoint_mul,core_sa,annihilation_adjoint,
    map_smulₛₗ,Complex.conj_ofReal,neg_sub]
  rfl

theorem defect_zero (s c : ℝ) (hi : i ∈ A) (b : Bool) (t : ℝ)
    (hx : ParticleCap x n) (hn : n+4 ≤ N) :
    defect s c A i b N t x = 0 := by
  rw [defect_apply,core_annihilation s c hi b t hx (by omega),neg_add_cancel]

theorem defect_adjoint_zero (s c : ℝ) (hi : i ∈ A) (b : Bool) (t : ℝ)
    (hx : ParticleCap x n) (hn : n+4 ≤ N) :
    (defect s c A i b N t).adjoint x = 0 := by
  rw [defect_adjoint_apply,core_creation s c hi b t hx (by omega),neg_add_cancel]

/-- The weak error involves only the two high-sector remainders. The two
low-sector approximants need not be orthogonal projections. -/
theorem defect_pair (s c : ℝ) (hi : i ∈ A) (b : Bool) (t : ℝ)
    (x y : Space) {x₀ y₀ : Space} (hx : ParticleCap x₀ n) (hy : ParticleCap y₀ n)
    (hn : n+4 ≤ N) :
    ⟪x,defect s c A i b N t y⟫_ℂ =
      ⟪x-x₀,defect s c A i b N t (y-y₀)⟫_ℂ := by
  rw [map_sub,defect_zero s c hi b t hy hn,sub_zero,inner_sub_left,
    ← ContinuousLinearMap.adjoint_inner_left _ y x₀,defect_adjoint_zero s c hi b t hx hn,
    inner_zero_left,sub_zero]

#print axioms defect_zero
#print axioms defect_adjoint_zero
#print axioms defect_pair

end ADM.Quantum.Osgood.Quadratic
