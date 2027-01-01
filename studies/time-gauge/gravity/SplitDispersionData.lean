import SplitDispersionTensor

/-! # Reading the actual kinetic and curvature expressions from axial site data -/
noncomputable section
namespace ADM.Split.Dispersion
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat FlatPair
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
variable {n : ℕ}

/-- The five scalar entries of the fields and their stencil derivatives at one site. -/
structure DataAt (L : Second) (z : Raw n) (s : Cell n) (U V A B J : ℝ) : Prop where
  metric : ∀ i j, read z s (q i j) = delta i j + U * pol i j
  momentum : ∀ i j, read z s (p i j) = V / 2 * pol i j
  near : ∀ a i j, read z s (dq r1 a i j) = along A a * pol i j
  far : ∀ a i j, read z s (dq r2 a i j) = along B a * pol i j
  second : ∀ a b i j, read z s (L a b i j) = hessian J a b * pol i j

private theorem sub_read (z : Raw n) (s : Cell n) (e f : E) :
    read z s (.sub e f) = read z s e - read z s f := rfl

namespace DataAt
variable {L : Second} {z : Raw n} {s : Cell n} {U V A B J : ℝ} (h : DataAt L z s U V A B J)

include h

theorem determinant : read z s deltaE = detQ U := by
  simp +decide [deltaE,read_mul,sub_read,read_add,h.metric,delta,pol,detQ]
  ring

theorem cof (i j : I) : read z s (cofE i j) = if i = j then cofactor U i else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp +decide [cofE,read_mul,sub_read,h.metric,delta,pol,cofactor,detQ] <;> ring

theorem kinetic_exact : read z s kinetic = (detQ U)^2 * (V^2/2) := by
  simp +decide [kinetic,pairE,loweredE,read_mul,read_total,sub_read,h.determinant,h.momentum,
    h.metric,read_half,Fin.sum_univ_three,delta,pol]
  ring

private theorem gamma_near (k i j : I) :
    read z s (gammaE r1 k i j) = connection U A k i j := by
  simp [gammaE,read_total,read_mul,h.cof,firstE,read_half,sub_read,read_add,h.near,connection,
    christ,ite_mul]

private theorem gamma_far (k i j : I) :
    read z s (gammaE r2 k i j) = connection U B k i j := by
  simp [gammaE,read_total,read_mul,h.cof,firstE,read_half,sub_read,read_add,h.far,connection,
    christ,ite_mul]

private theorem gamma_deriv (a k i j : I) :
    read z s (gammaWith L a k i j) = connectionD U A B J a k i j := by
  simp [gammaWith,read_total,read_mul,h.cof,firstWith,read_half,sub_read,read_add,h.second,
    h.determinant,h.near,h.gamma_far,connectionD,christ,ite_mul]

theorem ricci_diag (i : I) : read z s (ricciWith L i i) = ricciDiag U A B J i := by
  simp only [ricciWith,read_total,sub_read,read_add,read_mul,h.gamma_deriv,h.gamma_near,
    h.gamma_far,ricciDiag]

theorem potential_exact :
    read z s (potentialWith L) =
      -2 * U * (detQ U)^2 * J - detQ U * (3/2 + U^2/2) * A * B := by
  simp only [potentialWith,sub_read,read_coeff,map_zero,zero_sub,pairE,read_total,read_mul,
    h.cof,ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte,h.ricci_diag,potential_contraction]

theorem normal_exact : read z s (normalWith L) =
    (detQ U)^2 * (V^2/2 - 2*U*J) - detQ U * (3/2 + U^2/2) * A * B := by
  rw [normalWith,read_mul,read_coeff,map_one,one_mul,read_add,h.kinetic_exact,h.potential_exact]
  ring

#print axioms DataAt
#print axioms determinant
#print axioms cof
#print axioms kinetic_exact
#print axioms ricci_diag
#print axioms potential_exact
#print axioms normal_exact
end DataAt
end ADM.Split.Dispersion
