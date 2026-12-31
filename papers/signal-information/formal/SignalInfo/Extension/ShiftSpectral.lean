import SignalInfo.Extension.Shifted

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {r : ℝ} {X Y : CMat E}

theorem shiftSpectral (x : X.PosSemidef) (y : Y.PosSemidef) (h : 0 < r) :
    let A := fun i => x.isHermitian.eigenvalues i + r
    let B := fun j => y.isHermitian.eigenvalues j + r
    shiftedD x y h = ∑ z : E × E, weights x y z * (rel (A z.1) (B z.2) - A z.1 + B z.2) := by
  intro A B
  let U := x.isHermitian.eigenvectorUnitary
  let V := y.isHermitian.eigenvectorUnitary
  let P : Frame E := star V * U
  have logCong {M : CMat E} (m : M.PosSemidef) :
      logSupport (shiftPositive m h).posSemidef = inBasis m.isHermitian.eigenvectorUnitary
        (Real.log ∘ fun i => m.isHermitian.eigenvalues i + r) := by
    have k := (shiftPositive m h).isHermitian
    exact spectralCongr k.eigenvectorUnitary m.isHermitian.eigenvectorUnitary
      k.eigenvalues _ ((spec k).symm.trans (shiftSpec m r)) Real.log
  have e : V.valᴴ * inBasis U A * V.val = inBasis P A := by
    change _ = V.valᴴ * U.val * D A * (V.valᴴ * U.val)ᴴ
    rw [inBasis,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have u : (inBasis U A * inBasis V (Real.log ∘ B)).trace.re =
      ∑ i, ∑ j, ‖P.val j i‖^2 * (A i * Real.log (B j)) := by
    conv_lhs => arg 1; arg 1; rhs; unfold inBasis
    rw [pin,e,sum_comm (f := fun i j => ‖P.val j i‖^2 * (A i * Real.log (B j)))]
    simp only [inBasis,row_at,Complex.ofReal_re,row,Function.comp_apply,Finset.sum_mul,mul_assoc]
  rw [shiftedD,relative,← selfTerm (shiftPositive x h).posSemidef,logCong x,logCong y,
    shiftSpec x r,shiftSpec y r,inBasis_mul,traceBasis,traceBasis,traceBasis,u,Fintype.sum_prod_type]
  simp only [Complex.ofReal_re]
  change (∑ i, A i * Real.log (A i)) - _ - (∑ i, A i) + (∑ i, B i) =
    ∑ i, ∑ j, ‖P.val j i‖^2 * (rel (A i) (B j) - A i + B j)
  simp only [rel,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    columns P A,rows P B,columns P (fun i => A i * Real.log (A i))]

end SignalRead.Extension
