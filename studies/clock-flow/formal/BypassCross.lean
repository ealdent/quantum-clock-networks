import ClockFlow.BypassVariable

/-! For unequal degrees, the extra requirement is equality of the two
amplitudes on the occupied source, including the relative phase. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

def allCounts (H : D → Operator I) (R U V : Operator I) :=
  ∀ f g, anyCount H f → anyCount H g → f U*R*(g U)ᴴ=f V*R*(g V)ᴴ

variable {n : ℕ} {f g : Expression I}

theorem uses.adapt (a : uses H n f) : anyCount H f :=
  ⟨1,fun _ => f,fun _ => ⟨_,a⟩,fun _ => by simp⟩

theorem allCounts.fixed_count (h : allCounts H R U V) : identical H R U V :=
  fun _ _ _ a b => h _ _ a.adapt b.adapt

theorem allCounts.controls (h : allCounts H R U V) : U*R=V*R := by
  simpa only [id_eq,conjTranspose_one,Matrix.mul_one] using h _ _
    (uses.box (H:=H)).adapt (uses.part (here_one H)).adapt

theorem any_grade (u : allowed H U) (v : allowed H V) (r : 0 ≤ R) (w : R ∈ symmetries H) :
    allCounts H R U V ↔ hidden H R (Vᴴ*U) ∧ U*R=V*R := by
  refine ⟨fun h => ⟨(linear_criterion u v r w).mp h.fixed_count,h.controls⟩,?_⟩
  intro k f g a b
  have h := (slot_equivalence v).mpr k
  rw [a.on_source v h,Matrix.mul_assoc,right_switch (nonneg_iff_posSemidef.mp r).isHermitian
    (b.on_source v h),Matrix.mul_assoc]

end ClockFlow.Repeat
