import ModularTime.PencilGram

noncomputable section
namespace ModularTime.Three
open Set Submodule
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*} [Fintype J]

variable [DecidableEq J] {A : Lab J H} {B : Lab J K} {e : J}
  {w : H} {i j : J}

namespace Resolved
variable (m : Resolved A B)
include m

theorem stacked (i : J) (u v : J ⊕ J) :
    ⟪stack A i u,stack A i v⟫_ℝ = ⟪stack B i u,stack B i v⟫_ℝ := by
  cases u with
  | inl r =>
    cases v with
    | inl s => exact m.gram r s
    | inr s => exact m.cross i r s
  | inr r =>
    cases v with
    | inl s =>
      rw [real_inner_comm,real_inner_comm (stack B i (.inl s)) (stack B i (.inr r))]
      exact m.cross i s r
    | inr s =>
      simp only [stack,Sum.elim_inr,Lab.row,Lab.idemp]
      exact m.cross i r s

variable [CompleteSpace H] [CompleteSpace K]

theorem build (R : Rich A w e) (p : i ≠ e) :
    ∃ W : H →ₗᵢ[ℝ] K, Lift A B i W := by
  obtain ⟨W,h⟩ := gram_map _ _ (m.stacked i) (R.dense_stack p)
  exact ⟨W,fun r => h (.inl r),fun r => h (.inr r)⟩

theorem along (R : Rich A w e) (l : ∀ x, A.P e x = x) (r : ∀ x, B.P e x = x)
    {W : H →ₗᵢ[ℝ] K} (f : Lift A B i W) (path : Relation.ReflTransGen (Edge A w) i j) :
    Lift A B j W := by
  induction path with
  | refl => exact f
  | @tail k j _ p ih =>
    by_cases a : j = e
    · subst j
      exact ⟨f.on_v,fun u => by simp only [Lab.row,l,r,f.on_v]⟩
    obtain ⟨U,t⟩ := m.build R a
    have same : ∀ u, W (A.v u) = U (A.v u) :=
      fun u => (ih.on_v u).trans (t.on_v u).symm
    have eq : W = U := by
      apply R.ext same p
      apply missing_pair W U _ (A.row j k)
      · apply R.on_perp same
        rw [inner_add_left,R.anti]
      rw [ih.on_row,t.on_row]
      exact (m.reverse k j).symm
    rwa [eq]

theorem intertwine (R : Rich A w e) (l : ∀ x, A.P e x = x) (r : ∀ x, B.P e x = x) :
    ∃ W : H →ₗᵢ[ℝ] K, W A.g = B.g ∧ ∀ i x, W (A.P i x) = B.P i (W x) := by
  obtain ⟨o,a,c⟩ := R.connected
  obtain ⟨W,f⟩ := m.build R a
  refine ⟨W,?_,fun i x => ?_⟩
  · simpa only [Lab.v,l,r] using f.on_v e
  by_cases b : i = e
  · subst i; rw [l,r]
  exact (m.along R l r f (c i b)).pass R b x

theorem data (R : Rich A w e) (l : ∀ x, A.P e x = x) (r : ∀ x, B.P e x = x) :
    Same A B e := by
  obtain ⟨W,u,v⟩ := m.intertwine R l r
  refine ⟨l,r,fun i j k b c => ?_⟩
  have h := congrArg (fun x => ‖x‖^2) (run_map W u v [(k,true),(j,c),(i,b)])
  simpa only [W.norm_map,run,Lab.ask,if_true] using h
end Resolved

end ModularTime.Three
