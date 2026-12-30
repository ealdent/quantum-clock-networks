import ModularTime.SquareSeries

/-! An extreme frequency of the square survives. The real
parameter dimension is four per positive mode, plus a constant. -/
namespace ModularTime.Squares
open Real Finset Set MeasureTheory Returns Unwrap Dates Comparison
open scoped ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I]
variable {r : I → ℝ} {n : ℕ}

theorem highest (s : Function.Injective r) (u : ∀ i, 0 < r i)
    (no : ∀ i j, r j ≠ r i+r i) (p : Model I) (d : ∃ i, p.1 i ≠ 0)
    (t : ℝ) (h : ∀ m, jet (list r) (coeff p) m t = 0) : False := by
  classical
  let S := univ.filter fun i => p.1 i ≠ 0
  have m (i : I) : i ∈ S ↔ p.1 i ≠ 0 := by simp [S]
  obtain ⟨i,w⟩ := d
  obtain ⟨a,o,l⟩ := exists_max_image S r ⟨i,(m i).mpr w⟩
  have le (j : I) (v : p.1 j ≠ 0) : r j ≤ r a := l j ((m j).mpr v)
  have g := u a
  have live := (m a).mp o
  refine isolated (list r) (coeff p) (.inl (a,a)) (ne_of_gt (add_pos g g))
    (div_ne_zero (mul_ne_zero live live) (by norm_num)) ?_ ?_ t h
  · rintro (⟨j,k⟩|⟨j,k⟩|j|j) y e
    all_goals simp only [coeff,list,Sum.elim_inl,Sum.elim_inr] at y e
    · have j' := le j (by intro z;exact y (by simp [z]))
      have k' := le k (by intro z;exact y (by simp [z]))
      rw [s (show r j = r a by linarith),s (show r k = r a by linarith)]
    · linarith [u k,le j (by intro z;exact y (by simp [z]))]
    · exact (no a j e).elim
    linarith
  rintro (⟨j,k⟩|⟨j,k⟩|j|j) y e
  all_goals simp only [coeff,list,Sum.elim_inl,Sum.elim_inr] at y e
  · linarith [u j,u k]
  · linarith [u j,le k (by intro z;exact y (by simp [z]))]
  · linarith [u j]
  linarith

theorem excluded (s : Function.Injective r) (u : ∀ i, 0 < r i)
    (no : ∀ i j, r j ≠ r i+r i) (size : 4*Fintype.card I+1 < n) :
    ∀ᵐ T : Fin n → ℝ, ∀ a b : I → ℂ, ∀ c : ℝ,
      (∀ j, wave r a (T j)^2 = wave r b (T j)+c) → ∀ i, a i = 0 := by
  let D : Set (Model I) := {p | ∃ i, p.1 i ≠ 0}
  let G := fun m (z : Model I × ℝ) => jet (list r) (coeff z.1) m z.2
  have f : Module.finrank ℝ (Model I) < n := by
    simp [Model,Module.finrank_prod,Module.finrank_pi_fintype,Complex.finrank_real_complex]
    omega
  have e := Dates.eliminate (F := G) D (jet_smooth _ _ good)
    (fun p => jet_deriv _ (coeff p)) (highest s u no) f
  have y : ∀ᵐ T : Fin n → ℝ, T ∉ bad G D n := by simpa [ae_iff]
  filter_upwards [y] with T h
  intro a b c l i
  by_contra ne
  refine h ⟨(a,b,c),⟨i,ne⟩,?_⟩
  intro j
  simp [G,expansion,l]

end
end ModularTime.Squares
