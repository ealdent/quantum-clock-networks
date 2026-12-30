import ModularTime.CliffComplete

noncomputable section
namespace ModularTime.Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Set Submodule
local instance realSpace : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
variable {I V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {R : I → Op H} {C : I → I → ℝ} {g : H} {n : ℕ}

theorem gram (a : ∀ i, Bit (R i)) (unit : ‖g‖=1)
    (u : AlgebraOn R g C n) (i j : I) : ⟪R i g,R j g⟫_ℝ = C i j := by
  have w := u i j g (branch_mem (l := []) (Nat.zero_le _))
  rw [vector,sub_eq_zero] at w
  have t := congrArg (fun v => ⟪g,v⟫_ℂ) w
  dsimp only at t
  rw [inner_add_right,← (a i).sym g,← (a j).sym g,inner_smul_right,inner_self_eq_norm_sq_to_K,
    unit,RCLike.ofReal_one] at t
  have z := congrArg Complex.re t
  simp at z
  have s := real_inner_comm (R i g) (R j g)
  simp only [real_inner_eq_re_inner ℂ,RCLike.re_to_complex] at s ⊢
  linarith only [z,s]

/-- Real-linear relations between Gram vectors pass to the actual first
vectors. Their complex span can be smaller. -/
theorem transport {X : I → H} {f : I → V}
    (h : ∀ i j, ⟪X i,X j⟫_ℝ = ⟪f i,f j⟫_ℝ)
    {S : Set I} (x : I) (p : f x ∈ span ℝ (f '' S)) :
    X x ∈ span ℂ (X '' S) := by
  have k : ∀ z ∈ span ℝ (f '' S), ∃ y : H, y ∈ span ℝ (X '' S) ∧
      ∀ i, ⟪X i,y⟫_ℝ = ⟪f i,z⟫_ℝ := by
    intro z b
    induction b using Submodule.span_induction with
    | mem v b =>
      obtain ⟨j,w,rfl⟩ := b
      exact ⟨X j,subset_span (mem_image_of_mem _ w),fun i => h i j⟩
    | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨y,s,q⟩ := hv
      obtain ⟨y',s',q'⟩ := hw
      exact ⟨y+y',add_mem s s',fun i => by rw [inner_add_right,q,q',inner_add_right]⟩
    | smul r v _ hv =>
      obtain ⟨y,s,q⟩ := hv
      exact ⟨r • y,smul_mem _ _ s,fun i => by rw [real_inner_smul_right,q,real_inner_smul_right]⟩
  obtain ⟨y,v,t⟩ := k _ p
  have b : ∀ i, ⟪X i,X x-y⟫_ℝ = 0 := by
    intro i
    rw [inner_sub_right,t,h,sub_self]
  have q : y ∈ span ℝ (range X) := by
    exact span_mono (Set.image_subset_range X S) v
  have c : ⟪y,X x-y⟫_ℝ = 0 := by
    clear v t
    generalize X x-y=w at b ⊢
    induction q using Submodule.span_induction with
    | mem v w => obtain ⟨i,rfl⟩ := w; exact b i
    | zero => exact inner_zero_left _
    | add _ _ _ _ a d => rw [inner_add_left,a,d,zero_add]
    | smul _ _ _ a => rw [real_inner_smul_left,a,mul_zero]
  have eq : X x-y=0 := (inner_self_eq_zero (𝕜:=ℝ)).mp (by
    rw [inner_sub_left,b,c,sub_self])
  rw [sub_eq_zero.mp eq]
  exact span_le_restrictScalars ℝ ℂ _ v

end ModularTime.Clifford

