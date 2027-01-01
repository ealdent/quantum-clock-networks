import TorusQuadraticCCR
import TorusQuadraticMomentBase
import TorusGravitonWaveSqueeze

/-! # Matrix elements of the cutoff Heisenberg equations -/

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
variable {s c t a k ε : ℝ} {x y : Space} {n m N : ℕ} {A : Finset Site} {i : Site}
open Pair (waveDen waveNum gain)

namespace Heisenberg
variable (s c : ℝ) (A : Finset Site) (i : Site) (b : Bool) (N : ℕ) (x y : Space)

/-- A lowering matrix element in the cutoff dynamics. -/
def lower (t : ℝ) : ℂ :=
  ⟪(corePath s c A N).evolve 1 0 t x,
    annihilation (.inr (i,b)) N ((corePath s c A N).evolve 1 0 t y)⟫_ℂ

/-- The matrix element of the exact boundary defect. -/
def remainder (t : ℝ) : ℂ :=
  ⟪(corePath s c A N).evolve 1 0 t x,
    defect s c A i b N t ((corePath s c A N).evolve 1 0 t y)⟫_ℂ

theorem swapped (t : ℝ) : conj (lower s c A i (!b) N y x t) =
    ⟪(corePath s c A N).evolve 1 0 t x,
      creation (.inr (i,!b)) N 0 ((corePath s c A N).evolve 1 0 t y)⟫_ℂ := by
  rw [lower,inner_conj_symm,annihilation,ContinuousLinearMap.adjoint_inner_left]

theorem rate (G : TorusUnitary.Path Space) (D : Space →L[ℂ] Space) (x y : Space) (t : ℝ) :
    HasDerivAt (fun r => ⟪G.evolve 1 0 r x,D (G.evolve 1 0 r y)⟫_ℂ)
      (Complex.I * ⟪G.evolve 1 0 t x,
        G.H t (D (G.evolve 1 0 t y)) - D (G.H t (G.evolve 1 0 t y))⟫_ℂ) t := by
  have hg : HasDerivAt (fun r => D (G.evolve 1 0 r y))
      (D ((-Complex.I * ((1:ℝ):ℂ)) • G.H t (G.evolve 1 0 t y))) t :=
    (D.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (G.evolve_derivative 1 0 t y)
  refine ((G.evolve_derivative 1 0 t x).inner ℂ hg).congr_deriv ?_
  simp only [Complex.ofReal_one,mul_one,map_smul,inner_smul_left,inner_smul_right,
    map_neg,Complex.conj_I,neg_neg,inner_sub_right]
  rw [← ContinuousLinearMap.adjoint_inner_left (G.H t),
    show (G.H t).adjoint = G.H t from G.hermitian t]
  ring

theorem lower_derivative (t : ℝ) :
    HasDerivAt (lower s c A i b N x y)
      (-Complex.I * ((Pair.A (gain s c i) t : ℂ) * lower s c A i b N x y t +
        (Pair.B (gain s c i) t : ℂ) * conj (lower s c A i (!b) N y x t)) +
        Complex.I * remainder s c A i b N x y t) t := by
  refine (rate (corePath s c A N) (annihilation (.inr (i,b)) N) x y t).congr_deriv ?_
  rw [swapped,remainder,defect_apply,inner_add_right,inner_add_right,inner_smul_right,inner_smul_right]
  change Complex.I * ⟪(corePath s c A N).evolve 1 0 t x,
    core s c A N t (annihilation (.inr (i,b)) N ((corePath s c A N).evolve 1 0 t y)) -
    annihilation (.inr (i,b)) N (core s c A N t ((corePath s c A N).evolve 1 0 t y))⟫_ℂ = _
  unfold lower
  ring

theorem upper_derivative (t : ℝ) :
    HasDerivAt (fun r => conj (lower s c A i (!b) N y x r))
      (Complex.I * ((Pair.A (gain s c i) t : ℂ) * conj (lower s c A i (!b) N y x t) +
        (Pair.B (gain s c i) t : ℂ) * lower s c A i b N x y t) -
        Complex.I * conj (remainder s c A i (!b) N y x t)) t := by
  refine (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t
    (lower_derivative s c A i (!b) N y x t)).congr_deriv ?_
  change conj _ = _
  simp only [map_add,map_mul,map_neg,Complex.conj_I,neg_neg,Complex.conj_ofReal,
    starRingEnd_self_apply,Bool.not_not,neg_mul,sub_eq_add_neg]

#print axioms swapped
#print axioms rate
#print axioms lower_derivative
#print axioms upper_derivative
end Heisenberg

end ADM.Quantum.Osgood.Quadratic
