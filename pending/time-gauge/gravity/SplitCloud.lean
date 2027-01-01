import SplitCloudOrdered

/-! # Universal vacuum contraction and the error on fixed polynomial states -/
noncomputable section
namespace ADM.Split.Cloud
open SplitLimit SplitWick Grid
open Wave.Cube (Frequency)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {κ : Type} [DecidableEq κ]

section Vacuum
variable {α : Type} [DecidableEq α]

/-- The scalar of complete cross-contractions for the unit site amplitude. -/
def vacuum_scalar (ls : List (List (Label α κ))) : ℂ :=
  gram 1 (ordered (Grid.family α κ 1) ls 1)

theorem vacuum_nonempty (a : Label α κ) (l : List (Label α κ)) :
    gram 1 ((Grid.family α κ 1).W (a::l) 1) = 0 := by
  rw [Grid.apply_cons,MvPolynomial.pderiv_one,map_zero,smul_zero,add_zero,gram_smul_right,
    ←gram_lower,MvPolynomial.pderiv_one]
  simp [gram]

theorem vacuum_bound (ls : List (List (Label α κ))) {k d : ℕ}
    (hk : ls.length ≤ k) (hd : ∀ l ∈ ls, l.length ≤ d) :
    ‖vacuum_scalar ls‖ ≤ cost (k*d) k := by
  let G := Grid.family α κ 1
  have h (l : List (Label α κ)) : ‖test 1 1 (G.W l)‖ ≤ 1 := by
    cases l with
    | nil => simp [test_apply,gram_unit]
    | cons a l => rw [test_apply,vacuum_nonempty]; simp
  have he := ordered_compare G G rfl contraction_bound (test 1 1) 0 (k*d) k 1 zero_le_one
    (fun _ => True) (fun w _ _ => by rw [LinearMap.zero_apply,sub_zero]; exact h w)
    ls hk (total_length hk hd) (fun _ _ => trivial)
  rw [LinearMap.zero_apply,sub_zero,mul_one] at he
  exact he

end Vacuum

/-- In any product of at most k normalized words, the completely contracted
term is the vacuum scalar times the external inner product. The rest contains
at least one free slot, uniformly over all choices of the site labels. -/
theorem ordered_vacuum (u v : Poly Frequency κ) (k d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j (ls : List (Word j κ)), ls.length ≤ k →
      (∀ l ∈ ls, l.length ≤ d) →
      ‖gram u (ordered (S j κ) ls v) - vacuum_scalar ls * gram u v‖ ≤ C * (t j)⁻¹ := by
  obtain ⟨C,hC,h⟩ := word_bound u v (k*d)
  refine ⟨cost (k*d) k * C,mul_pos (cost_pos _ _) hC,fun j ls hk hd => ?_⟩
  let G := Grid.family (Site (W.index j)) κ 1
  let R : Op (Site (W.index j)) κ →ₗ[ℂ] ℂ := gram u v • test 1 1
  have hr (U) : R U = gram 1 (U 1) * gram u v := mul_comm _ _
  have hi := inv_nonneg.mpr (t_pos j).le
  have hw (l : Word j κ) (hl : l.length ≤ k*d) :
      ‖test u v ((S j κ).W l) - R (G.W l)‖ ≤ C * (t j)⁻¹ := by
    rw [test_apply,hr]
    cases l with
    | nil =>
      simp only [Family.W_nil,Module.End.one_apply,gram_unit,MvPolynomial.coeff_zero_one,
        one_mul,sub_self,norm_zero]
      exact mul_nonneg hC.le hi
    | cons a l =>
      rw [vacuum_nonempty,zero_mul,sub_zero]
      refine (h j _ hl).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      simpa only [pow_one] using pow_le_pow_of_le_one hi (inv_le_one_of_one_le₀ (one_le_t j))
        (show 1 ≤ (a::l).length by simp)
  have he := ordered_compare (S j κ) G rfl contraction_bound (test u v) R (k*d) k _
    (mul_nonneg hC.le hi) (fun _ => True) (fun l hl _ => hw l hl)
    ls hk (total_length hk hd) (fun _ _ => trivial)
  rw [hr,←mul_assoc] at he
  exact he

/-- The two-word case, written with the original operator products. -/
theorem pair_vacuum (u v : Poly Frequency κ) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j (l m : Word j κ), l.length ≤ d → m.length ≤ d →
      let G := Grid.family (Site (W.index j)) κ 1
      ‖gram u (((S j κ).W l * (S j κ).W m) v) -
        gram 1 ((G.W l * G.W m) 1) * gram u v‖ ≤ C * (t j)⁻¹ := by
  obtain ⟨C,hC,h⟩ := ordered_vacuum u v 2 d
  refine ⟨C,hC,fun j l m hl hm => ?_⟩
  simpa only [vacuum_scalar,ordered_cons,ordered_nil,mul_one] using
    h j [l,m] le_rfl (by simp [hl,hm])

#print axioms vacuum_nonempty
#print axioms vacuum_bound
#print axioms ordered_vacuum
#print axioms pair_vacuum
end ADM.Split.Cloud
