import Formal.ClockReflection
import Formal.ClockLeakage

/-!
Read two commuting binary observables by local projection, including all
four outcome pairs. The product expectation is the difference between
agreement and disagreement. Prove continuity of any such score.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Bell
open Readout

variable {X : Type} [Fintype X]

open Intervention
variable (A B : Test X) (k : Together A B) (u v : X → ℂ)

theorem combine (x y : X → ℂ) :
    weight (x+y) + weight (x-y) = 2 * (weight x + weight y) := by
  have m := difference x y 1
  have p := difference x y (-1)
  simp only [map_one,map_neg,Complex.normSq_neg,one_mul,neg_one_mul,sub_neg_eq_add,
    Complex.neg_re] at m p
  rw [Pi.add_def,Pi.sub_def,m,p]; ring

def same := weight (yes A (yes B u)) + weight (no A (no B u))
def opposite := weight (yes A (no B u)) + weight (no A (yes B u))

include k in
theorem correlation :
    same A B u + opposite A B u = weight u ∧
    same A B u - opposite A B u = avg (joint A B k) u := by
  have hp : yes A (yes B u) + no A (no B u) = yes (joint A B k) u := by
    have h1 : A.act (yes B u) = (2:ℂ)⁻¹ • (A.act u + A.act (B.act u)) := by
      rw [split_yes,map_smul,map_add]
    have h2 : A.act (no B u) = (2:ℂ)⁻¹ • (A.act u - A.act (B.act u)) := by
      rw [split_no,map_smul,map_sub]
    funext x
    simp only [Pi.add_apply,yes,no,h1,h2,joint,LinearMap.comp_apply,Pi.smul_apply,
      smul_eq_mul,Pi.sub_apply]
    ring
  have eq : weight (yes (joint A B k) u) = same A B u := by
    rw [← hp]
    have a := branches A (yes B u)
    have b := branches A (no B u)
    let x := yes A (yes B u)
    let y := no A (no B u)
    have c : A.act (x+y) = x-y := by rw [map_add,a.2.1,b.2.2,sub_eq_add_neg]
    have d : weight (x-y) = weight (x+y) := by rw [← c,preserves]
    have t := combine x y
    rw [d] at t
    change weight (x+y) = weight x + weight y
    linarith
  unfold same opposite at *
  constructor <;> linarith [(conserved A (yes B u)).1,(conserved A (no B u)).1,
    (conserved B u).1,(conserved (joint A B k) u).1,(conserved (joint A B k) u).2]

def read (a : Bool × X) := if a.1 then yes A u a.2 else no A u a.2

theorem read_unit : weight (read A u) = weight u := by
  simpa only [weight,Fintype.sum_prod_type,Fintype.sum_bool,read,if_true,Bool.false_eq_true,
    if_false] using (conserved A u).1

theorem read_yes : hit (fun p => p.1 = true) (read A u) = weight (yes A u) := by
  simp [hit,read,Fintype.sum_prod_type,weight]

theorem stable (p : weight u = 1) (r : weight v = 1) (c : ℂ) :
    (avg A u - avg A v)^2 ≤ 4 * weight (u - c • v) := by
  have h : hit (fun z => ¬ z.1 = true) (read A u) ≤ 1 - hit (fun z => z.1 = true) (read A u) := by
    rw [projected,projected]
    exact (eq_sub_of_add_eq' ((total _ _).trans ((read_unit A u).trans p))).le
  have b := with_loss _ ((read_unit A v).trans r) le_rfl h c
  have d : (fun x => read A u x - c * read A v x) = read A (u - c • v) := by
    funext ⟨s,x⟩
    cases s <;> simp [read,yes,no,map_sub,map_smul] <;> ring
  rw [read_yes,read_yes,read_unit,p,sub_self,zero_add,d,read_unit] at b
  rw [show avg A u - avg A v = -2 * (weight (yes A v) - weight (yes A u)) by
    linarith [plus A u,plus A v],mul_pow]
  nlinarith

end ClockNetwork.Bell
