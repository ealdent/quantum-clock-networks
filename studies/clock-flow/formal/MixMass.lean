import ClockFlow.MixColumn

/-! A single phase of i on a column concentrates at least half
the probability on the chosen surviving coordinate. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {C : Kit I} {U V : Local I} {v : I → ℂ} {i j : I} {z : ℂ}

def mass (v : I → ℂ) (i : I) := Complex.normSq (v i)

omit [Fintype I] [DecidableEq I] in
theorem pos : 0 < mass v i ↔ v i ≠ 0 := Complex.normSq_pos

theorem column.pair_bound (h : column C v) (n : i ≠ j) :
    mass v i + mass v j ≤ 1 := by
  have b := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset I))
    (f:=fun a => Complex.normSq (v a)) (fun a _ _ => Complex.normSq_nonneg _)
  rw [h.total,sum_pair n] at b
  exact b

omit [Fintype I] in
theorem half (v : I → ℂ) (i : I) :
    1/2 ≤ Complex.normSq (shift v Complex.I i i) := by
  rw [shift_entry,if_pos rfl,mul_assoc,Complex.mul_conj]
  rw [Complex.normSq_apply]
  simp only [Complex.add_re,Complex.mul_re,Complex.sub_re,
    Complex.add_im,Complex.mul_im,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
  nlinarith only [sq_nonneg (Complex.normSq (v i)-1/2)]

omit [Fintype I] in
theorem shifted_mass (n : j ≠ i) (v : I → ℂ) (z : ℂ) :
    Complex.normSq (shift v z j i) = Complex.normSq (z-1) * mass v j * mass v i := by
  simp only [shift_entry,if_neg n,zero_add,Complex.normSq_mul,Complex.normSq_conj,mass]

theorem concentrate (h : column C v) (n : i≠j) (a : v i≠0) (b : v j≠0) :
    ∃ w, column C w ∧ w i ≠ 0 ∧ w j ≠ 0 ∧ 1/2 ≤ mass w i ∧
      ∀ l, v l=0 → w l=0 := by
  let w := fun l => shift v Complex.I l i
  have p : 1/2 ≤ mass w i := half v i
  have q : 0 < mass w j := by
    change 0 < Complex.normSq (shift _ _ _ _)
    rw [shifted_mass n.symm]
    apply mul_pos (mul_pos _ (pos.mpr b)) (pos.mpr a)
    norm_num [Complex.normSq_sub]
  refine ⟨w,⟨_,i,h.turn Complex.normSq_I,fun _ => rfl⟩,
    pos.mp (by linarith),pos.mp q,p,?_⟩
  intro l z
  have k : l≠i := fun d => a (d ▸ z)
  simp [w,shift_entry,k,z]

end ClockFlow.Mixing
