import SplitThinBase
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Sparse exact quadrature on a fixed finite set of times -/
noncomputable section
namespace ADM.Split.Clock
open Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 900000
set_option maxRecDepth 2200

/-- Real convex combinations with at most d+1 positive labels.
The coefficients use the original index set even for repeated images. -/
theorem sparse_weights {α X : Type} [Fintype α] [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (u : α → X) {x : X} (hx : x ∈ convexHull ℝ (Set.range u)) :
    ∃ p : α → ℝ, (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧ (∑ a, p a • u a) = x ∧
      (univ.filter fun a => 0 < p a).card ≤ Module.finrank ℝ X + 1 := by
  classical
  obtain ⟨ι,hι,z,w,hz,hi,hpos,hw,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have pick (i : ι) : ∃ a, u a = z i := hz (Set.mem_range_self i)
  choose f hf using pick
  let p (a : α) := ∑ i, if f i = a then w i else 0
  refine ⟨p,?_,?_,?_,?_⟩
  · exact fun a => sum_nonneg fun i _ => ite_nonneg (hpos i).le le_rfl
  · unfold p
    rw [sum_comm]
    simpa only [sum_ite_eq,mem_univ,if_true] using hw
  · unfold p
    simp only [sum_smul,ite_smul,zero_smul]
    rw [sum_comm]
    simpa only [sum_ite_eq,mem_univ,if_true,hf] using he
  have hs : (univ.filter fun a => 0 < p a) ⊆ univ.image f := by
    intro a ha
    by_contra hn
    have hneq (i) : f i ≠ a := fun h => hn (mem_image.mpr ⟨i,mem_univ _,h⟩)
    have hp := (mem_filter.mp ha).2
    simp [p,hneq] at hp
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [card_univ]
  exact hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)

variable {m : ℕ} {E : Fin m → ℝ}

/-- Every time supplies one complex matrix of pairwise phase products. -/
private def row (F : TimeFrame E) (a : Fin F.n) (i : Fin m × Fin m) : ℂ :=
  conj (phase (E i.1) (F.time a)) * phase (E i.2) (F.time a)

private theorem row_identity (F : TimeFrame E) :
    (fun i : Fin m × Fin m => if i.1 = i.2 then (1:ℂ) else 0) ∈
      convexHull ℝ (Set.range (row F)) := by
  have hp : 0 < (F.n:ℝ) := by exact_mod_cast F.pos
  have hu : (∑ _ : Fin F.n, (F.n:ℝ)⁻¹) = 1 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']
  have h := (convex_convexHull ℝ (Set.range (row F))).sum_mem
    (fun _ _ => (inv_pos.mpr hp).le) hu
    (fun a _ => subset_convexHull ℝ _ (Set.mem_range_self (f:=row F) a))
  refine Set.mem_of_eq_of_mem ?_ h
  funext i
  simp only [sum_apply,Pi.smul_apply,Complex.real_smul,←mul_sum,row,F.tight,
    Complex.ofReal_inv,Complex.ofReal_natCast]
  split
  · exact (inv_mul_cancel₀ (show (F.n:ℂ) ≠ 0 by exact_mod_cast F.pos.ne')).symm
  exact (mul_zero _).symm

private theorem row_dimension (m : ℕ) :
    Module.finrank ℝ (Fin m × Fin m → ℂ) = 2*m^2 := by
  rw [Module.finrank_pi_fintype]
  simp only [Complex.finrank_real_complex,sum_const,card_univ,Fintype.card_prod,
    Fintype.card_fin,smul_eq_mul]
  ring

theorem thin_nonempty (F : TimeFrame E) : Nonempty (ThinFrame F) := by
  obtain ⟨p,hn,ht,he,hc⟩ := sparse_weights (row F) (row_identity F)
  rw [row_dimension] at hc
  refine ⟨⟨p,hn,ht,?_,hc⟩⟩
  intro i l
  simpa only [sum_apply,Pi.smul_apply,Complex.real_smul,row,mul_assoc] using
    congrFun he (i,l)

#print axioms sparse_weights
#print axioms thin_nonempty
end ADM.Split.Clock
