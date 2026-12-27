import Frontiers.programmable_measurements.extensions.Universal

/-! The convex hull really allows classical relabelling with private
randomness. The reported alphabet can differ from the original one. -/
namespace ProgMenu
open ProgMeas Matrix Finset
open scoped ComplexOrder
noncomputable section

variable {d n m : ℕ}

def relabel (f : Fin n → Fin m) (P : Target d n) : Target d m :=
  fun j => ∑ i, if f i = j then P i else 0

theorem relabel_mem {P : Target d n} (h : P ∈ allSharp d n) (f : Fin n → Fin m) :
    relabel f P ∈ allSharp d m := by
  obtain ⟨r,a,hH,hs,hp,hu,ht⟩ := h
  have block (i : Fin n) (j : Fin m) :
      P i * relabel f P j = if f i = j then P i else 0 := by
    unfold relabel
    rw [Matrix.mul_sum, sum_eq_single i]
    · simp only [mul_ite, Matrix.mul_zero, hs]
    · intro k _ hk
      simp [mul_ite, hp i k hk.symm]
    · simp
  have both (j k : Fin m) : relabel f P j * relabel f P k =
      if j = k then relabel f P j else 0 := by
    unfold relabel at *
    rw [Matrix.sum_mul]
    by_cases he : j = k
    · subst k
      simp only [ite_mul,block,Matrix.zero_mul,↓reduceIte]
      apply sum_congr rfl
      intro i _
      split_ifs <;> rfl
    · rw [if_neg he]
      apply sum_eq_zero
      intro i _
      by_cases hij : f i = j
      · rw [if_pos hij,block,hij,if_neg he]
      · rw [if_neg hij,Matrix.zero_mul]
  refine ⟨fun j => ∑ i, if f i = j then r i else 0,?_,?_,fun j => by simp [both],
    fun j k hne => by rw [both,if_neg hne],?_,?_⟩
  · rw [sum_comm]
    simpa using a
  · intro j
    rw [IsHermitian,relabel,conjTranspose_sum]
    apply sum_congr rfl
    intro i _
    split
    · exact (hH i).eq
    · exact conjTranspose_zero
  · unfold relabel
    rw [sum_comm]
    simpa using hu
  · intro j
    rw [relabel, trace_sum, Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    split
    · exact ht i
    · simp

def mixLabels (p : Fin n → Fin m → ℝ) (P : Target d n) : Target d m :=
  fun j => ∑ i, p i j • P i

theorem label_marginal (p : Fin n → Fin m → ℝ) (total : ∀ i, ∑ j, p i j = 1)
    (i : Fin n) (j : Fin m) :
    ∑ f : Fin n → Fin m, (∏ k, p k (f k)) * (if f i = j then (1:ℝ) else 0) = p i j := by
  let w := fun (k : Fin n) (l : Fin m) =>
    p k l * (if i = k then (if l = j then (1:ℝ) else 0) else 1)
  have row (k : Fin n) : (∑ l, w k l) = if i = k then p k j else 1 := by
    by_cases h : i = k
    · simp [w,h,mul_ite]
    · simp [w,h,total]
  have a : (∏ k, ∑ l, w k l) = p i j := by
    simp only [row]
    exact Fintype.prod_ite_eq i (fun k => p k j)
  rw [Fintype.prod_sum w] at a
  refine Eq.trans (sum_congr rfl ?_) a
  intro f _
  rw [show (∏ k, w k (f k)) = _ from prod_mul_distrib]
  rw [Fintype.prod_ite_eq i (fun k => if f k = j then (1:ℝ) else 0)]

theorem stochastic {P : Target d n} (h : P ∈ allSharp d n)
    (p : Fin n → Fin m → ℝ) (prob : ∀ i j, 0 ≤ p i j) (total : ∀ i, ∑ j, p i j = 1) :
    mixLabels p P ∈ simulable d m := by
  let w := fun f : Fin n → Fin m => ∏ k, p k (f k)
  have h₀ : ∀ f ∈ univ, 0 ≤ w f := fun f _ => prod_nonneg (fun k _ => prob k (f k))
  have h₁ : ∑ f, w f = 1 := by
    unfold w
    rw [← Fintype.prod_sum p]
    simp [total]
  have h₂ : ∀ f ∈ univ, relabel f P ∈ simulable d m :=
    fun f _ => subset_convexHull ℝ _ (relabel_mem h f)
  have z := (convex_convexHull ℝ (allSharp d m)).sum_mem h₀ h₁ h₂
  suffices mixLabels p P = ∑ f, w f • relabel f P by rwa [this]
  funext j
  simp only [mixLabels, Finset.sum_apply, Pi.smul_apply, relabel, Finset.smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← label_marginal p total i j, sum_smul]
  apply sum_congr rfl
  intro f _
  split <;> simp [w]

theorem physical {P : Target d m} (h : P ∈ simulable d m) : IsPOVM P := by
  have cv : Convex ℝ {A : Target d m | IsPOVM A} := by
    rintro A ⟨a,b⟩ B ⟨c,e⟩ x y hx hy t
    refine ⟨fun j => ((a j).smul hx).add ((c j).smul hy),?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, sum_add_distrib, ← Finset.smul_sum, b,e,← add_smul,
      t,one_smul]
  apply convexHull_min _ cv h
  rintro A ⟨_,_,u⟩
  exact isProjMeas_isPOVM u

theorem binary : simulable d 2 = {P : Target d 2 | IsPOVM P} := by
  ext P
  refine ⟨physical,fun h => ?_⟩
  obtain ⟨w,Q,u,v,s,t⟩ := binary_povm_convex_proj (show IsPOVM P from h)
  have hs (k : Fin (d+1)) (_ : k ∈ univ) : Q k ∈ simulable d 2 := by
    apply subset_convexHull
    exact ⟨![k.val,d-k.val],by simp [Fin.sum_univ_two];omega, s k⟩
  have e : P = ∑ k, w k • Q k := by
    funext j
    rw [t j,Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    simp [Complex.coe_smul]
  rw [e]
  exact (convex_convexHull ℝ _).sum_mem (fun k _ => u k) v hs

end
end ProgMenu
