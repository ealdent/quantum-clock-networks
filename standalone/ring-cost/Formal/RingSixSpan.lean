import Formal.RingSixTrace

/-!
Elementary consequences of the trace pairing. In particular three
independent matrices have no common nonzero left or right kernel.
-/
noncomputable section
namespace RingSix

def basis {k : Type*} [Field k] (i : D) : V k := fun j => if i = j then 1 else 0

section Algebra
variable {k : Type*} [Field k]

theorem dot_basis (u : V k) (i) : dot (basis i) u = u i := by
  rcases casesD i with rfl|rfl <;> simp [dot,basis]
theorem dot_basis' (u : V k) (i) : dot u (basis i) = u i := by rw [dot_comm,dot_basis]
theorem pair_outer (u v : V k) (A : M k) : pair (outer u v) A = dot v (act A u) := by
  simp only [pair_eq,dot,act,outer]; ring

theorem dot_annihilate {u v : V k} (p : ∀ i, u i * v i = 0) : dot u v = 0 := by
  simp only [dot,p,add_zero]

theorem vs_nonzero {u : V k} (p : u ≠ 0) : ∃ i, u i ≠ 0 := by
  by_contra! h
  exact p (funext h)

theorem ms_nonzero {A : M k} (p : A ≠ 0) : ∃ i j, A i j ≠ 0 := by
  by_contra! h
  exact p (funext fun i => funext (h i))

theorem left_injective {A : M k} (p : det A ≠ 0) :
    Function.Injective (mm A) := by
  intro B C h
  funext i j
  apply mul_left_cancel₀ p
  rw [← adj_left,← adj_left,h]

omit [Field k] in
theorem cell_trn (A : M k) : trn (trn A) = A := rfl

end Algebra

variable {A : Triple ℂ}

theorem indep_diff {I : Type*} {T : I → M ℂ} (p : LinearIndependent ℂ T)
    {i j : I} (n : i ≠ j) (a : ℂ) : a • T i ≠ T j := by
  intro h
  have v : T i ∈ Submodule.span ℂ (T '' (Set.univ \ {j})) :=
    Submodule.subset_span ⟨i,⟨Set.mem_univ _,n⟩,rfl⟩
  have x := Submodule.smul_mem _ a v
  rw [h] at x
  exact one_ne_zero (p.eq_zero_of_smul_mem_span j 1 (by rwa [one_smul]))

theorem no_right (p : LinearIndependent ℂ A) {u : V ℂ} (k : ∀ i, act (A i) u = 0) :
    u = 0 := by
  by_contra n
  obtain ⟨j,h⟩ := vs_nonzero n
  have s (a : D) (i) : pair (outer u (basis a)) (A i) = 0 := by
    rw [pair_outer,k,dot_basis]; rfl
  have d : outer u (basis 0) ≠ 0 := by
    intro e
    exact h (by simpa [outer,basis] using congrFun (congrFun e j) 0)
  obtain ⟨c,e⟩ := common_line p (s 0) (s 1) d
  exact h (by simpa [outer,basis] using (congrFun (congrFun e j) 1).symm)

theorem no_left (p : LinearIndependent ℂ A) {u : V ℂ} (k : ∀ i, act (trn (A i)) u = 0) :
    u = 0 := by
  by_contra n
  obtain ⟨j,h⟩ := vs_nonzero n
  have s (a : D) (i) : pair (outer (basis a) u) (A i) = 0 := by
    rw [pair_outer,transpose,k,dot_basis]; rfl
  have d : outer (basis 0) u ≠ 0 := by
    intro e
    exact h (by simpa [outer,basis] using congrFun (congrFun e 0) j)
  obtain ⟨c,e⟩ := common_line p (s 0) (s 1) d
  exact h (by simpa [outer,basis] using (congrFun (congrFun e 1) j).symm)

theorem no_all_right (p : LinearIndependent ℂ A) {X : M ℂ}
    (q : ∀ i, mm (A i) X = 0) : X = 0 := by
  funext i j
  have h : trn X j = 0 := by
    apply no_right p
    intro l
    funext r
    rw [act,← mm_apply,q]; rfl
  exact congrFun h i

theorem no_all_left (p : LinearIndependent ℂ A) {X : M ℂ}
    (q : ∀ i, mm X (A i) = 0) : X = 0 := by
  funext i
  apply no_left p
  exact fun l => congrFun (q l) i

/-- An invertible slice would send two independent matrices into the
    same one-dimensional annihilator. -/
theorem slice_singular {B C : Triple ℂ} (p : LinearIndependent ℂ B) (q : LinearIndependent ℂ C)
    {X : M ℂ} {i j : J} (ij : i ≠ j)
    (u : ∀ l, tri X (B i) (C l) = 0) (v : ∀ l, tri X (B j) (C l) = 0) : det X = 0 := by
  by_contra n
  have inj := left_injective n
  have f : mm X (B i) ≠ 0 := by
    intro h
    exact p.ne_zero i (inj (by rw [h]; funext r s; simp [mm_apply,dot,trn]))
  obtain ⟨a,e⟩ := common_line q u v f
  rw [← mm_scale_right] at e
  exact indep_diff p ij a (inj e)

theorem lit_det {X : M ℂ} {B C : Triple ℂ} (p : LinearIndependent ℂ B)
    (q : LinearIndependent ℂ C) (i : J)
    (off : ∀ j k, j ≠ i ∨ k ≠ i → tri X (B j) (C k) = 0) : det X = 0 := by
  rcases casesJ i with rfl|rfl|rfl
  · exact slice_singular p q (i := 1) (j := 2) (by decide) (fun _ => off _ _ (.inl (by decide)))
      (fun _ => off _ _ (.inl (by decide)))
  · exact slice_singular p q (i := 0) (j := 2) (by decide) (fun _ => off _ _ (.inl (by decide)))
      (fun _ => off _ _ (.inl (by decide)))
  · exact slice_singular p q (i := 0) (j := 1) (by decide) (fun _ => off _ _ (.inl (by decide)))
      (fun _ => off _ _ (.inl (by decide)))

end RingSix
