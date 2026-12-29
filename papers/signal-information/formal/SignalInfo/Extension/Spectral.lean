import SignalInfo.Extension.Score

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {X Y : CMat E}

theorem rowOf (x : X.PosSemidef) (V : Frame E) (j : E) :
    (V.valᴴ * X * V.val) j j =
      ↑(row (V.valᴴ * x.isHermitian.eigenvectorUnitary.val) x.isHermitian.eigenvalues j) := by
  conv_lhs => rw [spec x.isHermitian]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ _ V.val,
    ← row_at,conjTranspose_mul,conjTranspose_conjTranspose]

def weights (x : X.PosSemidef) (y : Y.PosSemidef) (r : E × E) :=
  ‖(y.isHermitian.eigenvectorUnitary.valᴴ * x.isHermitian.eigenvectorUnitary.val) r.2 r.1‖^2

theorem weightsSupport (x : X.PosSemidef) (y : Y.PosSemidef)
    (s : ∀ v, Y *ᵥ v = 0 → X *ᵥ v = 0) (r : E × E)
    (h : y.isHermitian.eigenvalues r.2 = 0) :
    weights x y r * x.isHermitian.eigenvalues r.1 = 0 := by
  let V := y.isHermitian.eigenvectorUnitary
  have e := y.isHermitian.mulVec_eigenvectorBasis r.2
  rw [h,zero_smul,← y.isHermitian.eigenvectorUnitary_col_eq] at e
  have d : (V.valᴴ * X * V.val) r.2 r.2 = 0 := by
    rw [Matrix.mul_assoc]
    change _ ⬝ᵥ (X *ᵥ V.val.col r.2) = 0
    rw [s _ e,dotProduct_zero]
  rw [rowOf x,Complex.ofReal_eq_zero] at d
  exact (sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (sq_nonneg _) (x.eigenvalues_nonneg i))).mp d r.1 (mem_univ _)

theorem relativeSpectral (x : X.PosSemidef) (y : Y.PosSemidef) :
    let a := x.isHermitian.eigenvalues
    let b := y.isHermitian.eigenvalues
    relative x y = ∑ r : E × E, weights x y r * (rel (a r.1) (b r.2) - a r.1 + b r.2) := by
  intro a b
  let P : Frame E := star y.isHermitian.eigenvectorUnitary * x.isHermitian.eigenvectorUnitary
  have tr {A : CMat E} (h : A.PosSemidef) : A.trace.re = ∑ i, h.isHermitian.eigenvalues i := by
    conv_lhs => rw [show A = inBasis _ _ from spec h.isHermitian,traceBasis,Complex.ofReal_re]
  have u : (X * logSupport y).trace.re =
      ∑ i, ∑ j, ‖P.val j i‖^2 * (a i * Real.log (b j)) := by
    rw [logSupport,inBasis,pin,sum_comm (f := fun i j => ‖P.val j i‖^2 * (a i * Real.log (b j)))]
    simp only [rowOf x,Complex.ofReal_re,row,Function.comp_apply,Finset.sum_mul,mul_assoc]
    rfl
  rw [relative,tr x,tr y,u,vNEntropy,neg_neg,Fintype.sum_prod_type]
  change (∑ i, a i * Real.log (a i)) - _ - _ + _ =
    ∑ i, ∑ j, ‖P.val j i‖^2 * (rel (a i) (b j) - a i + b j)
  simp only [rel,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    columns P a,rows P b,columns P (fun i => a i * Real.log (a i))]
  rfl

end SignalRead.Extension
