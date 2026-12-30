import ModularTime.CliffComplete

noncomputable section
namespace ModularTime.Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Set Submodule
variable {I V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {R : I → Op H} {f : I → V} {g : H} {n : ℕ} {x y : V} {A B : Op H}

/-- Linear combinations of the proposed Gram vectors with the same
real coefficients applied to the actual reflections. -/
inductive Lift (R : I → Op H) (f : I → V) : V → Op H → Prop
  | label (i : I) : Lift R f (f i) (R i)
  | zero : Lift R f 0 0
  | add {x y : V} {A B : Op H} :
      Lift R f x A → Lift R f y B → Lift R f (x+y) (A+B)
  | scale (r : ℝ) {x : V} {A : Op H} :
      Lift R f x A → Lift R f (r • x) ((r:ℂ) • A)

theorem represent (R : I → Op H) (h : x ∈ span ℝ (range f)) : ∃ A, Lift R f x A := by
  induction h using Submodule.span_induction with
  | mem t b => obtain ⟨i,rfl⟩ := b; exact ⟨_,.label i⟩
  | zero => exact ⟨_,.zero⟩
  | add _ _ _ _ u v =>
    obtain ⟨_,a⟩ := u
    obtain ⟨_,b⟩ := v
    exact ⟨_,a.add b⟩
  | smul r _ _ u =>
    obtain ⟨_,a⟩ := u
    exact ⟨_,a.scale r⟩

theorem Lift.sym (p : Lift R f x A) (a : ∀ i, Bit (R i)) (v w : H) :
    ⟪A v,w⟫_ℂ = ⟪v,A w⟫_ℂ := by
  induction p with
  | label i => exact (a i).sym v w
  | zero => simp
  | add _ _ s t => rw [LinearMap.add_apply,LinearMap.add_apply,inner_add_left,inner_add_right,s,t]
  | scale r _ t =>
    rw [LinearMap.smul_apply,LinearMap.smul_apply,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,t]

theorem Lift.moves (p : Lift R f x A) {v : H} (u : v ∈ sector R g n) :
    A v ∈ sector R g (n+1) := by
  induction p with
  | label i => exact next_sector i u
  | zero => exact Submodule.zero_mem _
  | add _ _ s t => exact add_mem s t
  | scale r _ t => exact smul_mem _ _ t

theorem Lift.swap (p : Lift R f x A) (y : V) (B : Op H)
    {v : H} (h : ∀ i, defect (R i) B ⟪f i,y⟫_ℝ v=0) : defect A B ⟪x,y⟫_ℝ v=0 := by
  induction p with
  | label i => exact h i
  | zero => simp [vector]
  | @add x z P Q _ _ s t =>
    rw [vector,sub_eq_zero] at s t
    rw [vector,sub_eq_zero,LinearMap.add_apply,LinearMap.add_apply,map_add,inner_add_left,
      Complex.ofReal_add,mul_add,add_smul,← s,← t]
    module
  | scale r _ t =>
    rw [vector,sub_eq_zero] at t
    rw [vector,sub_eq_zero,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,
      ← smul_add,t,smul_smul,real_inner_smul_left,Complex.ofReal_mul]
    module

theorem switch (A B : Op H) (x y : V) (v : H) :
    defect A B ⟪x,y⟫_ℝ v = defect B A ⟪y,x⟫_ℝ v := by
  rw [vector,vector,real_inner_comm,add_comm (A (B v))]

def GramOn (R : I → Op H) (g : H) (f : I → V) (n : ℕ) :=
  AlgebraOn R g (fun i j => ⟪f i,f j⟫_ℝ) n

theorem Lift.ac (p : Lift R f x A) (q : Lift R f y B)
    (h : GramOn R g f n) {v : H} (u : v ∈ sector R g n) :
    defect A B ⟪x,y⟫_ℝ v=0 := by
  apply p.swap
  intro i
  rw [switch]
  exact q.swap _ _ (fun j => h j i v u)

theorem Lift.sq (p : Lift R f x A) (h : GramOn R g f n)
    {v : H} (u : v ∈ sector R g n) : A (A v) = (‖x‖^2:ℝ) • v := by
  have b := p.ac p h u
  rw [vector,sub_eq_zero,real_inner_self_eq_norm_sq,← two_smul ℂ,mul_smul] at b
  rw [← Complex.coe_smul]
  exact (smul_right_injective _ (by norm_num : (2:ℂ)≠0)) b

theorem Lift.eq (p : Lift R f x A) (q : Lift R f x B) (a : ∀ i, Bit (R i))
    (h : GramOn R g f n) {v : H} (u : v ∈ sector R g n) : A v=B v := by
  have m : Lift R f 0 (A-B) := by simpa [sub_eq_add_neg] using p.add (q.scale (-1))
  apply sub_eq_zero.mp
  change (A-B) v=0
  apply inner_self_eq_zero (𝕜:=ℂ) |>.mp
  rw [m.sym a,m.sq h u,norm_zero]
  simp

end ModularTime.Clifford

