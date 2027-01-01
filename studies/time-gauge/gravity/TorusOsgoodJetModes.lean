import TorusOsgoodPut

/-! # Only derivatives in the measured variables enter the uniform estimate -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 750000
variable {κ ι : Type} {e : ι ↪ κ}

variable [DecidableEq ι] [Fintype ι] {a d : ℝ} {f : CF ι}

omit [DecidableEq ι] in
theorem JetCap.probe {F : Probe ι} (h : JetCap univ F.env.val a d) :
    BddTwo F := ⟨h.contDiff,⟨_,fun z => h.first z (mem_univ _)⟩,⟨_,fun z => h.second z (mem_univ _)⟩⟩

theorem JetCap.partial (h : JetCap univ f a d) (i j : ι) (z : ι → ℂ) :
    ‖annihilate j (annihilate i f) z‖ ≤ ‖selector j‖ * (‖selector i‖ * a) * d^2 := by
  have hf : Differentiable ℝ f := fun x => h.diff (mem_univ x)
  have hd : Differentiable ℝ (fderiv ℝ f) := fun x => h.diff₂ (mem_univ x)
  have he := (selector i).differentiable.comp hd
  rw [selector_eq hf i,selector_eq he j,Function.comp_apply,
    fderiv_comp z (selector i).differentiableAt (hd z),(selector i).fderiv]
  refine ((selector j).le_opNorm _).trans ?_
  rw [mul_assoc ‖selector j‖,mul_assoc ‖selector i‖]
  exact mul_le_mul_of_nonneg_left (((selector i).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (h.second z (mem_univ _)) (norm_nonneg _))) (norm_nonneg _)

def jetRate (ι : Type) [DecidableEq ι] [Fintype ι] (a : ℝ) :=
  Real.sqrt (∑ i : ι, ∑ j : ι, (‖selector j‖ * (‖selector i‖ * a))^2)

variable [DecidableEq κ]

theorem JetCap.cost (e : ι ↪ κ) (F : Symbol2 κ) (z : κ → ℂ)
    (h : JetCap univ (F.env.val ∘ put e z) a d) :
    secondCost (Finset.univ.map e) F z ≤ (d^2)^2 * jetRate ι a ^ 2 := by
  unfold secondCost jetRate
  rw [Finset.sum_map,Real.sq_sqrt (by positivity),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_map,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have he := h.partial i j (z ∘ e)
  rw [hess_put,Function.comp_apply,put_self] at he
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (by rw [mul_pow,mul_comm])

#print axioms JetCap.partial
#print axioms JetCap.cost
end ADM.Quantum.Osgood
