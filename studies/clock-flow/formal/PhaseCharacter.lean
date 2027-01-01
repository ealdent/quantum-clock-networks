import Mathlib.Tactic.LinearCombination
import ClockFlow.PhaseCube
import ClockFlow.StaticMenu

/-! Four phases per coordinate suffice to remove every nonmatching
character in the matrix of a superoperator. -/
noncomputable section
namespace ClockFlow.PhaseOrbit
open scoped ComplexConjugate
open Cube Static
variable {I : Type*}

abbrev Signs (I : Type*) := Bits (I × Bool)
abbrev Cell (I : Type*) := I × I

def z (x : Signs I) (i : I) : ℂ :=
  (if x (i,false) then -1 else 1) * (if x (i,true) then Complex.I else 1)

def char (x : Signs I) (a b : I) := z x a * conj (z x b)

def factor (x : Signs I) (u v : Cell I) := char x u.1 u.2 * conj (char x v.1 v.2)

theorem z_norm (x : Signs I) (i : I) : ‖z x i‖ = 1 := by
  unfold z
  split_ifs <;> simp

theorem unit (x : Signs I) (u v : Cell I) : ‖factor x u v‖ = 1 := by
  simp [factor,char,z_norm]

theorem self (x : Signs I) (a : I) : char x a a = 1 := by
  rw [char,Complex.mul_conj,Complex.normSq_eq_norm_sq,z_norm]
  simp

theorem retained (x : Signs I) (u v : Cell I) (h : Aligned u.1 u.2 v.1 v.2) :
    factor x u v = 1 := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  change Aligned a b c d at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [factor,self]
  simp only [factor,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp [char,z_norm]

variable [DecidableEq I]

theorem apart {i j : I} (h : i ≠ j) (t : Bool) (x : Signs I) :
    z (Cube.flip (i,t) x) j = z x j := by simp [z,Cube.flip,h]

theorem sign (i : I) (x : Signs I) : z (Cube.flip (i,false) x) i = -z x i := by
  unfold z
  simp [Cube.flip]
  cases x (i,false) <;> cases x (i,true) <;> simp

theorem quarter (i : I) (x : Signs I) :
    z (Cube.flip (i,true) x) i ^ 2 = -(z x i ^ 2) := by
  simp only [z,mul_pow,Cube.flip,Prod.mk.injEq,Bool.true_eq_false,
    and_false,if_false,if_true]
  cases x (i,true) <;> simp

theorem transpose (a b : I) (h : a ≠ b) (x : Signs I) :
    factor (Cube.flip (a,true) x) (a,b) (b,a) = -factor x (a,b) (b,a) := by
  simp only [factor,char,map_mul,starRingEnd_apply,star_star,apart h]
  have g := quarter a x
  linear_combination (star (z x b))^2 * g

theorem changed (a b c d : I) (h : ¬ Aligned a b c d) :
    ∃ i, ∀ x, factor (Cube.flip i x) (a,b) (c,d) = -factor x (a,b) (c,d) := by
  by_cases p : a=b
  · subst b
    have ne : c ≠ d := by unfold Aligned at h; grind
    exact ⟨(c,false), fun x => by simp [factor,self]; simp [char,sign,apart ne]⟩
  by_cases q : c=d
  · subst d
    exact ⟨(a,false), fun x => by simp [factor,self]; simp [char,sign,apart p]⟩
  by_cases g : a=c
  · subst c
    have ne : b ≠ d := by unfold Aligned at h; grind
    exact ⟨(b,false),fun x => by simp [factor,char,sign,apart (Ne.symm p),apart ne]⟩
  by_cases k : a=d
  · subst d
    by_cases l : b=c
    · subst c
      exact ⟨(a,true),transpose a b p⟩
    exact ⟨(b,false),fun x => by simp [factor,char,sign,apart (Ne.symm p),apart l]⟩
  exact ⟨(a,false),fun x => by simp [factor,char,sign,apart p,apart g,apart k]⟩

theorem undisturbed (i : I) (t : Bool) (u v : Cell I) (x : Signs I)
    (a : i ≠ u.1) (b : i ≠ u.2) (c : i ≠ v.1) (d : i ≠ v.2) :
    factor (Cube.flip (i,t) x) u v = factor x u v := by
  simp only [factor,char,apart a,apart b,apart c,apart d]

end ClockFlow.PhaseOrbit
