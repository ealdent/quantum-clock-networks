import ClockFlow.MixReduce

/-! A target is generated exactly if it moves the classes as
some product of devices does. Within each class all unitaries occur. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {C : Kit I} {U V : Local I} {v : I → ℂ} {i j : I} {z : ℂ}

theorem segment (h : Reversible U) (a : inside C U) (D : Finset I) :
    ∃ V, Made C V ∧ inside C V ∧ ∀ j ∈ D, Fixed (V*U) j := by
  induction D using Finset.induction_on with
  | empty => exact ⟨1,.one,fun _ _ => id_link,by simp⟩
  | @insert i D _ ih =>
    obtain ⟨V,m,b,f⟩ := ih
    obtain ⟨W,r,d,q,p⟩ := block_fix (rev_mul m.unit h) (b.mul a) i
    refine ⟨_,r.mul m,d.mul b,fun j z => ?_⟩
    rw [Matrix.mul_assoc]
    rcases mem_insert.mp z with t|t
    · rwa [t]
    exact p _ (f j t)

theorem produce (h : Reversible U) (a : inside C U) : Made C U := by
  obtain ⟨V,m,_,q⟩ := segment h a univ
  have p : V*U=1 := by ext i j : 1; rw [q _ (mem_univ _) i,one_apply]
  have u : U=Vᴴ := by
    calc
      _ = Vᴴ*(V*U) := by rw [← Matrix.mul_assoc,m.unit.1,Matrix.one_mul]
      _ = Vᴴ := by rw [p,Matrix.mul_one]
  exact u.symm ▸ m.adj

inductive WordOf (C : Kit I) : Local I → Prop where
  | one : WordOf C 1
  | device {U : Local I} : basic C U → WordOf C U
  | mul {U V : Local I} : WordOf C U → WordOf C V → WordOf C (U*V)

theorem WordOf.made (v : WordOf C V) : Made C V := by
  induction v with
  | one => exact .one
  | device h => exact .device h
  | mul _ _ k l => exact k.mul l

theorem Made.erase_phases (h : Made C U) : ∃ V, WordOf C V ∧ Mixing.travels C U V := by
  induction h with
  | one => exact ⟨_,.one,Made.one.travels⟩
  | phase => exact ⟨_,.one,stationary (fun _ _ => mask_link) (fun _ _ => id_link)⟩
  | device h => exact ⟨_,.device h,(Made.device h).travels⟩
  | mul _ _ k l =>
    obtain ⟨_,x,a⟩ := k
    obtain ⟨_,y,b⟩ := l
    exact ⟨_,x.mul y,a.mul b⟩

theorem exact_control :
    Made C U ↔ Reversible U ∧ ∃ V, WordOf C V ∧
      ∀ ⦃i j k⦄, U i k ≠ 0 → V j k ≠ 0 → link C i j := by
  constructor
  · intro h
    obtain ⟨V,v,t⟩ := h.erase_phases
    exact ⟨h.unit,V,v,fun _ _ _ => t (.refl _)⟩
  rintro ⟨h,V,v,t⟩
  have g : inside C (U*Vᴴ) := by
    intro i j n
    obtain ⟨k,a,b⟩ := via n
    exact t a (by simpa using b)
  have w := v.made
  have p := (produce (rev_mul h (rev_adjoint w.unit)) g).mul w
  rwa [Matrix.mul_assoc,w.unit.1,Matrix.mul_one] at p

end ClockFlow.Mixing
