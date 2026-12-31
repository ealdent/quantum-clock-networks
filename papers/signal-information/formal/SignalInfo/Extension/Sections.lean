import SignalInfo.Extension.TraceNorm
import SignalInfo.Extension.Contraction

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {d : ℕ} (b : HilbertBasis ℕ ℂ H)

def projN (m : ℕ) (x : H) := ∑ i : Fin m, ⟪b i,x⟫_ℂ • b i

def coeff (m : ℕ) (v : Fin d → H) : Matrix (Fin m) (Fin d) ℂ :=
  Matrix.of fun i j => ⟪b i,v j⟫_ℂ

omit [CompleteSpace H] in
theorem projN_limit (x : H) : Tendsto (fun m => projN b m x) atTop (𝓝 x) := by
  simpa only [projN,b.repr_apply_apply,Finset.sum_range] using (b.hasSum_repr x).tendsto_sum_nat

omit [CompleteSpace H] in
theorem coeffSmall (m : ℕ) {v : Fin d → H} (o : Orthonormal ℂ v) :
    (1 - (coeff b m v)ᴴ * coeff b m v).PosSemidef := by
  have eq (i : Fin m) (x : H) : ⟪b i,projN b m x⟫_ℂ = ⟪b i,x⟫_ℂ := by
    have a (j : Fin m) : (i.val = j.val) ↔ i = j := Fin.val_inj
    simp [projN,inner_sum,inner_smul_right,orthonormal_iff_ite.mp b.orthonormal,a]
  have e (i j : Fin d) : ⟪projN b m (v i),v j - projN b m (v j)⟫_ℂ = 0 := by
    nth_rw 1 [projN]
    simp only [sum_inner,inner_smul_left,inner_sub_right,eq,sub_self]
  convert Matrix.posSemidef_gram ℂ (fun i => v i - projN b m (v i)) using 1
  ext i j
  rw [Matrix.gram_apply,inner_sub_left,e,sub_zero,inner_sub_right,orthonormal_iff_ite.mp o i j]
  simp only [Matrix.sub_apply,Matrix.one_apply,coeff,conjTranspose_apply,Matrix.mul_apply,
    Matrix.of_apply,Complex.star_def,inner_conj_symm,projN,inner_sum,inner_smul_right]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [CompleteSpace H] in
theorem sectionCoeff (m : ℕ) (v : Fin d → H) (A : H →L[ℂ] H) :
    sectionOf A (projN b m ∘ v) =
    (coeff b m v)ᴴ * sectionOf A (fun i : Fin m => b i) * coeff b m v := by
  ext i j
  simp only [sectionOf,coeff,projN,Function.comp_apply,Matrix.mul_apply,Matrix.of_apply,
    conjTranspose_apply,Complex.star_def,inner_conj_symm,map_sum,map_smul,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right]
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [CompleteSpace H] in
theorem sectionLim (v : Fin d → H) (A : H →L[ℂ] H) :
    Tendsto (fun m => sectionOf A (projN b m ∘ v)) atTop (𝓝 (sectionOf A v)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact (projN_limit b (v i)).inner ((A.continuous.tendsto _).comp (projN_limit b (v j)))

end SignalRead.Extension
