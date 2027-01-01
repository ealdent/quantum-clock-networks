import SplitRepeatFlow

/-! # Vacuum covariance of the symmetric momentum components -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM
open SplitWick.Wave.Cube (scale frame Frequency side)
variable {n : ℕ}

def vacuum : End →ₗ[ℂ] ℂ where
  toFun X := Grid.gram 1 (X 1)
  map_add' _ _ := Grid.gram_add_right _ _ _
  map_smul' _ _ := Grid.gram_smul_right _ _ _

theorem vact (U : End) : vacuum U = Grid.gram 1 (U 1) := rfl

abbrev Fock (n : ℕ) := W.system n Slot

def projectC (i j k l : I) : ℂ :=
  (1/2:ℂ) * ((if i=k ∧ j=l then 1 else 0) + (if j=k ∧ i=l then 1 else 0))

theorem proj_trace :
    (∑ i, ∑ j, (projectC i j i j - (1/2:ℂ) * projectC i i j j)) = 9/2 := by
  have h : (0:I) ≠ 2 := by decide
  have g : (1:I) ≠ 2 := by decide
  norm_num [Fin.sum_univ_three,projectC,h,Ne.symm h,g,Ne.symm g]

theorem vac_raw (x y : Cell n) (i j k l : I) :
    vacuum ((Fock n).φ (x,(i,j),true) * (Fock n).φ (y,(k,l),true)) =
      if x=y ∧ i=k ∧ j=l then (count n:ℂ)/2 else 0 := by
  rw [vact,Module.End.mul_apply]
  change Grid.gram 1 (((frame (n+1)).family Slot).φ _ (((frame (n+1)).family Slot).φ _ 1)) = _
  rw [Wave.Frame.two_point]
  simp only [Grid.C,Prod.mk.injEq]
  have hr : ((frame (n+1)).t:ℂ)^2 = (count n:ℂ)/2 := by
    change (Wave.Cube.siteScale (n+1):ℂ)^2 = _
    rw [←Complex.ofReal_pow,Wave.Cube.siteScale_sq,count]
    simp only [Complex.ofReal_div,Complex.ofReal_ofNat]
  rw [hr]

theorem vac_pp (x y : Cell n) (i j k l : I) :
    vacuum (tensor (Fock n) x true i j * tensor (Fock n) y true k l) =
      if x=y then (count n:ℂ)/2 * projectC i j k l else 0 := by
  simp only [tensor,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,map_smul,map_add,
    smul_eq_mul,vac_raw]
  by_cases h : x = y
  · simp only [h,↓reduceIte,true_and,projectC,@and_comm (i=l) (j=k),@and_comm (j=l) (i=k)]
    split_ifs <;> ring
  simp [h]

#print axioms vact
#print axioms proj_trace
#print axioms vac_raw
#print axioms vac_pp

end ADM.Split.Repeat
