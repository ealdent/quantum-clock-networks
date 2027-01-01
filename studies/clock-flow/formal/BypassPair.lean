import ClockFlow.BypassCross

/-! Sum and difference of a reference arm and an active arm make a
complete two-outcome instrument. Branches compare different use counts. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

def arms (V : Operator I) (b : Bool) : Expression I :=
  fun X => (1/2:ℂ) • (if b then X+V else X-V)

omit [Fintype I] [DecidableEq I] in
theorem bright (V X : Operator I) : arms V true X=(1/2:ℂ) • (X+V) := rfl
omit [Fintype I] [DecidableEq I] in
theorem dark (V X : Operator I) : arms V false X=(1/2:ℂ) • (X-V) := rfl

theorem arms_complete (u : U ∈ unitary (Operator I)) (v : V ∈ unitary (Operator I)) :
    complete (fun b => arms V b U) := by
  rw [complete,Fintype.sum_bool,bright,dark]
  simp only [conjTranspose_smul,conjTranspose_add,conjTranspose_sub,
    star_div₀,star_one,star_ofNat,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,before u,before v]
  module

theorem arms_adapt (v : allowed H V) (b : Bool) : anyCount H (arms V b) := by
  let c : ℂ := if b then 1/2 else -(1/2)
  let F : Fin 2 → Expression I := fun i =>
    if i=0 then fun X => (1/2:ℂ) • X else fun _ => c • V
  refine ⟨2,F,?_,?_⟩
  · intro i
    unfold F
    split
    · exact ⟨1,(uses.box (H:=H)).coefficient _⟩
    exact ⟨0,uses.part ((symmetries H).smul_mem _ (allowed_iff.mp v).2)⟩
  intro X
  cases b <;> simp [F,Fin.sum_univ_two,bright,dark,c,smul_add,sub_eq_add_neg]

theorem arms_here (v : allowed H V) (u : allowed H U) (b : Bool) :
    arms V b U ∈ symmetries H := by
  have m := (allowed_iff.mp u).2
  have n := (allowed_iff.mp v).2
  cases b with
  | true => exact (symmetries H).smul_mem _ ((symmetries H).add_mem m n)
  | false => exact (symmetries H).smul_mem _ ((symmetries H).sub_mem m n)

end ClockFlow.Repeat
