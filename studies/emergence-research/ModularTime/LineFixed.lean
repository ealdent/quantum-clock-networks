import ModularTime.LineSwap

noncomputable section
namespace ModularTime.HiddenLine
open Set Real Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {K X S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

variable {D : Table X K} {H' S' : Type*}
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  {R : Realization D H} {R' : Realization D H'}

namespace Coupled
variable {i : X} {x : H} {y : H'}

theorem outcome {s : X × Bool} (a : Coupled R R' s.1 x y) :
    Coupled R R' s.1 ((R.actual s).op x) ((R'.actual s).op y) := by
  rw [R.record,R'.record,Realization.answer,Realization.answer]
  split
  · exact a.project
  · exact a.sub a.project

theorem copied (s : X × Bool) (i : X) :
    Coupled R R' i ((R.actual s).op (R.W D.g)) ((R'.actual s).op (R'.W D.g)) := by
  rw [R.record,R'.record,Realization.answer,Realization.answer]
  split
  · rw [R.prepares,R'.prepares]
    exact visible _ _
  rw [R.prepares,R'.prepares]
  exact (visible _ _).sub (visible _ _)

theorem next (a : Coupled R R' i x y) (s : X × Bool) :
    Coupled R R' i ((R.ideal i s).op x) ((R'.ideal i s).op y) := by
  rw [R.acts,R'.acts]
  have b : Coupled R R' s.1 (R.swap i s.1 x) (R'.swap i s.1 y) := by
    obtain ⟨z,d,rfl,rfl⟩ := a
    refine ⟨z,d,?_,?_⟩ <;>
      rw [map_add,map_smul,Realization.swap_W,Realization.swap_h]
  obtain ⟨z,d,p,q⟩ := outcome (s := s) b
  refine ⟨z,d,?_,?_⟩
  · rw [p,map_add,map_smul,R.swap_W,R.swap_back]
  · rw [q,map_add,map_smul,R'.swap_W,R'.swap_back]

theorem constant (a : Coupled R R' i x y) (l : List (X × Bool)) :
    Coupled R R' i (run (R.ideal i) l x) (run (R'.ideal i) l y) := by
  induction l generalizing x y with
  | nil => exact a
  | cons s l ih => exact ih (a.next s)

theorem small (a : Coupled R R' i x y) {ε : ℝ} {j : X} (b : ‖R.h i - R.h j‖ ≤ ε) :
    ‖x-R.swap i j x‖ ≤ ε*‖x‖ := by
  obtain ⟨z,d,rfl,rfl⟩ := a
  have q : |d| ≤ ‖R.W z + d • R.h i‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_add_sq_real,real_inner_smul_right,R.hidden,norm_smul,R.normalized,
      Real.norm_eq_abs]
    nlinarith [sq_nonneg ‖R.W z‖]
  rw [map_add,map_smul,R.swap_W,R.swap_h,add_sub_add_left_eq_sub,← smul_sub,
      norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul b q (abs_nonneg _) ((norm_nonneg _).trans b)

end Coupled

namespace Realization

variable (R : Realization D H)

def patch (i : X) : Set H := {x | Coupled R R i x x}

theorem aligned {i : X} {ε : ℝ} (p : 0 ≤ ε) (b : ∀ j, ‖R.h i-R.h j‖ ≤ ε) (s : X × Bool) :
    Close (R.patch i) ε (R.actual s) (R.ideal i s) := by
  apply Test.close _ (R.swap_twice i s.1) _ p
  · exact fun _ v => Coupled.next v s
  · exact fun _ v => Coupled.sub v (Coupled.next v s)
  exact fun _ v => Coupled.small v (b _)

end Realization

end ModularTime.HiddenLine

