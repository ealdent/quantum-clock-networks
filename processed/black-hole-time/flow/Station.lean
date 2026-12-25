import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset

namespace BH
variable {V : Type} [Fintype V]

/-- Probability balance on every cut. Edges have no preferred orientation. -/
theorem cut (j : V → V → ℝ) (anti : ∀ x y, j x y = -j y x)
    (balance : ∀ x, ∑ y, j x y = 0) (s : Finset V) [DecidableEq V] :
    ∑ x ∈ s, ∑ y ∈ sᶜ, j x y = 0 := by
  have h : ∑ x ∈ s, ∑ y ∈ s, j x y = 0 := by
    have eq : (∑ x ∈ s, ∑ y ∈ s, j x y) = -(∑ x ∈ s, ∑ y ∈ s, j x y) := by
      calc
        _ = ∑ x ∈ s, ∑ y ∈ s, - j y x :=
          sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => anti x y))
        _ = _ := by rw [sum_comm]; simp_rw [sum_neg_distrib]
    linarith
  have q : (∑ x ∈ s, ∑ y ∈ s, j x y) + (∑ x ∈ s, ∑ y ∈ sᶜ, j x y) = 0 := by
    rw [← sum_add_distrib]
    exact sum_eq_zero (fun x _ => (sum_add_sum_compl s (j x)).trans (balance x))
  rwa [h,zero_add] at q

/-- A zero-sum current can have either sign on a subensemble.
    Its magnitude is limited by both the selected and omitted weights. -/
theorem compensation (p f : V → ℝ) (nn : ∀ v, 0 ≤ p v)
    (cap : ∀ v, |f v| ≤ 1) (neutral : ∑ i, p i*f i = 0)
    (s : Finset V) [DecidableEq V] :
    |∑ i ∈ s, p i*f i| ≤ min (∑ i ∈ s, p i) (∑ i ∈ sᶜ, p i) := by
  have small (a : Finset V) : |∑ i ∈ a, p i*f i| ≤ ∑ i ∈ a, p i := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))
    rw [abs_mul,abs_of_nonneg (nn i)]
    exact (mul_le_mul_of_nonneg_left (cap i) (nn i)).trans_eq (mul_one _)
  refine le_min (small s) ?_
  have h := (sum_add_sum_compl s (fun i => p i*f i)).trans neutral
  rw [eq_neg_of_add_eq_zero_left h, abs_neg]
  exact small _

/-- A directed preference between static sector sizes has no cycle bias. -/
theorem reciprocal (a b c x y z u v w : ℝ)
    (ab : a*x=b*u) (bc : b*y=c*v) (ca : c*z=a*w)
    (p : a*b*c ≠ 0) : x*y*z = u*v*w := by
  apply mul_left_cancel₀ p
  calc
    _ = (a*x)*(b*y)*(c*z) := by ring
    _ = _ := by rw [ab,bc,ca]; ring

/-- Equal bare energy, undirected couplings g and d, active frequency l.
    The two rows with opposite memory label are eigenvectors of the same
    constraint when l²=g²+d². No temporal index occurs. -/
theorem dark (g d l s : ℝ) (h : l^2=g^2+d^2) (hs : s^2=1) :
    g*(-s*l)+s*l*g=0 ∧ g*g+d*d+s*l*(-s*l)=0 ∧ d*(-s*l)+s*l*d=0 := by
  refine ⟨by ring,?_,by ring⟩
  nlinarith only [h,congrArg (fun v : ℝ => v*l^2) hs]

/-- Without the memory splitting, simultaneous stationarity of a
    nonselective C-collapse and its coherent parent forces the entire
    active trimer to be uniform. Applies componentwise in a common frame.
    Distinct variables allow complex matrix entries via real/imag parts. -/
theorem rigid (g d a b c ab ac bc : ℝ) (ng : g ≠ 0) (nd : d ≠ 0)
    (afterAB : g*(b-a)=0) (afterAC : -d*ab=0) (afterBC : d*(c-b)=0)
    (parentAC : g*bc-d*ab=0) (parentAB : g*(b-a)-d*ac=0) :
    a=b ∧ b=c ∧ ab=0 ∧ ac=0 ∧ bc=0 := by
  have u := (mul_eq_zero.mp afterAB).resolve_left ng
  have v := (mul_eq_zero.mp afterBC).resolve_left nd
  have e := (mul_eq_zero.mp afterAC).resolve_left (neg_ne_zero.mpr nd)
  have m : d*ac=0 := by linarith
  have n : g*bc=0 := by rw [e] at parentAC; linarith
  exact ⟨by linarith, by linarith,e,(mul_eq_zero.mp m).resolve_left nd,
    (mul_eq_zero.mp n).resolve_left ng⟩

#print axioms cut
#print axioms compensation
#print axioms reciprocal
#print axioms dark
#print axioms rigid
end BH
