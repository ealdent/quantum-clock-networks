import SplitAxialDataTensor
import SplitLaplaceWaveBase

/-! Exact stencil identities at a flat metric, with no restriction on momentum. -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

/-- Identity metric at all lattice sites before projection. -/
def Flat (z : Raw n) : Prop := ∀ (x : Cell n) (i j : I), z (x, (i,j), false) = delta i j

theorem flat_general (p : ℝ) (v a b : Cell n → ℝ) (t : ℝ) : Flat (general p v a b t) :=
  fun _ _ _ => rfl

theorem flat_data (p : ℝ) (a b : Cell n → ℝ) (t : ℝ) : Flat (data p a b t) :=
  flat_general p _ a b t

private theorem read_sub (z : Raw n) (x : Cell n) (e g : E) :
    read z x (.sub e g) = read z x e - read z x g := rfl

namespace Flat
variable {z : Raw n} (hz : Flat z) (x : Cell n)
include hz

theorem read_q (i j : I) : read z x (q i j) = delta i j := by
  unfold Flat at hz
  simp only [q, symField, read_mul, read_half, read_add, id_eq, read_letter, hz,
    delta_sym j i]
  ring

theorem read_kinetic :
    read z x kinetic = kineticNum delta (momentumAt z x) := by
  have hd : read z x deltaE = det (delta : Tensor ℝ) := by
    simp only [deltaE, read_mul, read_sub, read_add, hz.read_q, det]
  have hh : half ℝ = 1 / 2 := rfl
  simp only [kinetic, read_mul, read_sub, hd, read_half, pairE, read_total, loweredE,
    hz.read_q, read_p, kineticNum, pair, both, pow_two, hh]

theorem read_dq (r : Radius) (a i j : I) : read z x (dq r a i j) = 0 := by
  unfold Flat at hz
  simp only [dq, symField, read_mul, read_add, read_diff, read_letter, hz, sub_self,
    mul_zero, add_zero]

theorem read_ddq (a b i j : I) : read z x (ddq a b i j) = 0 := by
  unfold Flat at hz
  simp only [ddq, symField, read_mul, read_add, read_diff, read_letter, hz, sub_self,
    mul_zero, add_zero]

theorem read_secondEdge (a b i j : I) : read z x (Laplace.secondEdge a b i j) = 0 := by
  by_cases hab : a = b
  · subst b
    rw [Laplace.read_pure, hz.read_q, hz.read_q, hz.read_q, two_mul, sub_self, zero_div]
  · rw [Laplace.edge_mixed hab, hz.read_ddq]

theorem read_potentialWith (L : Dispersion.Second)
    (hL : ∀ a b i j : I, read z x (L a b i j) = 0) :
    read z x (Dispersion.potentialWith L) = 0 := by
  have hγ (r : Radius) (k i j : I) : read z x (gammaE r k i j) = 0 := by
    simp only [gammaE, firstE, read_total, read_mul, read_sub, read_add, hz.read_dq,
      add_zero, sub_self, mul_zero, sum_const_zero]
  have hγ' (a k i j : I) : read z x (Dispersion.gammaWith L a k i j) = 0 := by
    simp only [Dispersion.gammaWith, Dispersion.firstWith, read_total, read_mul, read_sub,
      read_add, hL, hγ, add_zero, sub_self, mul_zero, sum_const_zero]
  simp only [Dispersion.potentialWith, pairE, Dispersion.ricciWith, read_total, read_mul,
    read_sub, read_add, read_coeff, map_zero, hγ, hγ', mul_zero, sum_const_zero, add_zero,
    sub_self]

theorem read_potential : read z x potential = 0 :=
  hz.read_potentialWith x ddq (hz.read_ddq x)

theorem read_potentialEdge : read z x (Dispersion.potentialWith Laplace.secondEdge) = 0 :=
  hz.read_potentialWith x Laplace.secondEdge (hz.read_secondEdge x)

end Flat

#print axioms flat_general
#print axioms flat_data
#print axioms Flat.read_q
#print axioms Flat.read_kinetic
#print axioms Flat.read_dq
#print axioms Flat.read_ddq
#print axioms Flat.read_secondEdge
#print axioms Flat.read_potentialWith
#print axioms Flat.read_potential
#print axioms Flat.read_potentialEdge

end ADM.Split.AxialData
