import ClockFlow.MixRoot
import ClockFlow.RelativeLocal

/-! A single coherent switch between the idle and active settings,
and one fixed mixing operation on its two settings. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {U V : Local I} {i j k : I} {n m : ℤ}

def control (U : Local I) : Local (Bool × I) :=
  Matrix.of fun x y => if x.1=y.1 then
    (if x.1 then U else (1:Local I)) x.2 y.2 else 0

def coin (I : Type*) [DecidableEq I] : Local (Bool × I) :=
  RelativeCode.there I (spread Bool)

theorem control_unit (r : Reversible U) : Reversible (control U) := by
  have q : (control U)ᴴ * control U = 1 := by
    ext ⟨a,i⟩ ⟨b,j⟩ : 1
    have w := congrArg (fun V : Local I => V i j) r.1
    cases a <;> cases b <;>
      simp [Matrix.mul_apply,Fintype.sum_prod_type,control,one_apply] at w ⊢
    · by_cases n : i=j <;> simp [n,Ne.symm]
    exact w
  exact ⟨q,Matrix.mul_eq_one_comm.mp q⟩

theorem coin_unit (I : Type*) [DecidableEq I] [Fintype I] : Reversible (coin I) := by
  have q : (coin I)ᴴ * coin I = 1 := by
    ext ⟨a,i⟩ ⟨b,j⟩ : 1
    have w := congrArg (fun V : Local Bool => V a b) (full_gate (I:=Bool)).1
    by_cases e : i=j <;>
      simp [Matrix.mul_apply,Fintype.sum_prod_type,coin,RelativeCode.there,one_apply,e,Ne.symm,
        mul_ite] at w ⊢
    exact w
  exact ⟨q,Matrix.mul_eq_one_comm.mp q⟩

def switched (r : Reversible U) : Kit (Bool × I) where
  allows V := V = control U ∨ V = coin I
  valid V h := by
    rcases h with rfl|rfl
    · exact control_unit r
    exact coin_unit _

theorem coin_pair (r : Reversible U) (a b : Bool) (i : I) :
    link (switched r) (a,i) (b,i) := by
  have e (c : Bool) : coin I (c,i) (false,i) ≠ 0 := by
    simpa only [coin,RelativeCode.there,of_apply,if_true] using every_entry c false
  exact link.move (.inl (.inr rfl)) (.refl (false,i)) (e a) (e b)

theorem switch_edge (r : Reversible U) (h : U i j ≠ 0) :
    link (switched r) (false,i) (false,j) := by
  have x : control U (false,j) (false,j) ≠ 0 := by simp [control]
  have y : control U (true,i) (true,j) ≠ 0 := by simpa [control] using h
  exact (coin_pair r false true i).trans
    (link.move (.inl (.inl rfl)) (coin_pair r true false j) y x)

end ClockFlow.Mixing
