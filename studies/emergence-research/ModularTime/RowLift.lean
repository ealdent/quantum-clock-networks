import ModularTime.OneMissing

noncomputable section
namespace ModularTime.Three
open Set Submodule
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}

variable {A : Lab J H} {B : Lab J K} {e : J}
variable {w : H}

def stack (A : Lab J H) (i : J) : J ⊕ J → H :=
  Sum.elim A.v (A.row i)

theorem Same.stack_gram (s : Same A B e) (i : J) (j k : J ⊕ J) :
    ⟪stack A i j,stack A i k⟫_ℝ = ⟪stack B i j,stack B i k⟫_ℝ := by
  cases j with
  | inl j =>
    cases k with
    | inl k => exact s.gram j k
    | inr k => exact s.cross i j k
  | inr j =>
    cases k with
    | inl k =>
      rw [real_inner_comm, real_inner_comm (stack B i (.inl k)) (stack B i (.inr j))]
      exact s.cross i k j
    | inr k =>
      simp only [stack,Sum.elim_inr,Lab.row,Lab.idemp]
      exact s.cross i j k

structure Lift (A : Lab J H) (B : Lab J K) (i : J) (W : H →ₗᵢ[ℝ] K) : Prop where
  on_v : ∀ j, W (A.v j) = B.v j
  on_row : ∀ j, W (A.row i j) = B.row i j

variable [CompleteSpace H] {i j : J}

theorem Rich.dense_stack (R : Rich A w e) (a : i ≠ e) :
    Dense (span ℝ (range (stack A i)) : Set H) := by
  obtain ⟨k,g⟩ := R.active i a
  refine R.full _ ?_ (x := A.row i k) ⟨.inr k,rfl⟩ g
  rintro _ ⟨j,rfl⟩
  exact ⟨.inl j,rfl⟩

theorem lift_map [CompleteSpace K] (R : Rich A w e) (s : Same A B e)
    (a : i ≠ e) : ∃ W : H →ₗᵢ[ℝ] K, Lift A B i W := by
  obtain ⟨W,h⟩ := gram_map _ _ (s.stack_gram i) (R.dense_stack a)
  exact ⟨W,fun j => h (.inl j),fun j => h (.inr j)⟩

theorem Lift.pass {W : H →ₗᵢ[ℝ] K} (p : Lift A B i W)
    (R : Rich A w e) (a : i ≠ e) (x : H) : W (A.P i x) = B.P i (W x) := by
  let L := W.toContinuousLinearMap
  have eq : L.comp (A.P i) = (B.P i).comp L := by
    refine ContinuousLinearMap.ext_on (R.dense_stack a) ?_
    rintro _ ⟨j,rfl⟩
    change W (A.P i (stack A i j)) = B.P i (W (stack A i j))
    cases j with
    | inl j =>
      change W (A.row i j) = B.P i (W (A.v j))
      rw [p.on_row,p.on_v]; rfl
    | inr j =>
      change W (A.P i (A.row i j)) = B.P i (W (A.row i j))
      have d (C : Lab J H) : C.P i (C.row i j) = C.row i j := C.square _ _
      rw [d,p.on_row]
      exact (B.square _ _).symm
  exact DFunLike.congr_fun eq x
end ModularTime.Three
