import ModularTime.LineSecond
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
namespace ModularTime.HiddenLine
open Set Real Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {K X S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

variable {D : Table X K} {H' S' : Type*}
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  {R : Realization D H} {R' : Realization D H'}

namespace Realization

variable (R : Realization D H)

open Submodule

def yes (i : X) : Test H := ⟨R.P i,R.proj i,R.sym i⟩

def no (i : X) : Test H where
  op := 1 - R.P i
  twice x := by
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,map_sub,R.proj]
    abel
  sym x y := by
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
      inner_sub_left,inner_sub_right,R.sym]

def actual (i : X × Bool) := if i.2 then R.yes i.1 else R.no i.1

theorem record (i : X × Bool) (x : H) : (R.actual i).op x = R.answer i x := by
  rw [actual,answer]
  split <;> rfl

theorem written (l : List (X × Bool)) :
    run R.actual l (R.W D.g) = R.history l := by
  simp only [history,run,record]

def swap (i j : X) := (ℝ ∙ (R.h i - R.h j))ᗮ.reflection

theorem swap_twice (i j : X) : Function.Involutive (R.swap i j) := reflection_involutive _

theorem swap_W (i j : X) (x : K) : R.swap i j (R.W x) = R.W x := by
  apply reflection_mem_subspace_eq_self
  rw [mem_orthogonal_singleton_iff_inner_left]
  rw [inner_sub_right,R.hidden,R.hidden,sub_self]

theorem swap_h (i j : X) : R.swap i j (R.h i) = R.h j :=
  reflection_sub ((R.normalized i).trans (R.normalized j).symm)

theorem swap_back (i j : X) : R.swap i j (R.h j) = R.h i := by
  have z := R.swap_twice i j (R.h i)
  rwa [R.swap_h] at z

def ideal (i : X) (s : X × Bool) := Test.change (R.swap i s.1) (R.actual s)

theorem acts (i : X) (s : X × Bool) (x : H) :
    (R.ideal i s).op x = R.swap i s.1 ((R.actual s).op (R.swap i s.1 x)) :=
  Test.toChange _ (R.swap_twice i s.1) _ x

end Realization

end ModularTime.HiddenLine

