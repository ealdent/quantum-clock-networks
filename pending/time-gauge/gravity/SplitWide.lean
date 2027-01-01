import SplitBilinear
import SplitLift

/-! # The function space after the first normal action

Each new label is the average of the two oriented bilocal contractions.
This gives a calculus on the same configurations and variations. The
product rule for maps, second derivatives and symmetry are inherited
from genuine derivatives of the two-point integrals.
-/
noncomputable section
namespace Wheeler.Region
open TorusSpace Poly
variable {J : Type} [Fintype J] [DecidableEq J] {B : Region J}
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

namespace Family

def mean (a b : Family B) : Family B where
  value e z := (a.value e z + b.value e z) / 2
  mom e z := (1/2:ℝ) • (a.mom e z + b.mom e z)
  hess e z := (1/2:ℝ) • (a.hess e z + b.hess e z)
  first e z v := by
    rw [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, smul_eq_mul,
      one_div, inv_mul_eq_div]
    exact ((a.first e z v).add (b.first e z v)).div_const _
  second e z v w := by
    simp only [LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, smul_eq_mul]
    exact ((a.second e z v w).add (b.second e z v w)).const_mul _
  symm e z v w := by
    simp only [LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
      a.symm e z v w, b.symm e z v w]
  graph e z := ((a.graph e z).add (b.graph e z)).smul _
  cont z := ((a.cont z).add (b.cont z)).div_const _
  joint z i := by
    simp only [Pi.smul_apply, Pi.add_apply, map_smul, map_add, smul_eq_mul]
    exact continuous_const.mul ((a.joint z i).add (b.joint z i))

def total (f : J → Family B) : Family B where
  value e z := ∑ i, (f i).value e z
  mom e z := ∑ i, (f i).mom e z
  hess e z := ∑ i, (f i).hess e z
  first e z v := by
    rw [map_sum, LinearMap.sum_apply]
    exact HasDerivAt.fun_sum (fun i _ => (f i).first e z v)
  second e z v w := by
    simp only [LinearMap.sum_apply, map_sum]
    exact HasDerivAt.fun_sum (fun i _ => (f i).second e z v w)
  symm e z v w := by
    simp only [LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => (f i).symm e z v w
  graph e z := GraphContact.sum _ _ (fun i => (f i).graph e z)
  cont z := continuous_finset_sum _ (fun i _ => (f i).cont z)
  joint z i := by
    simp only [Finset.sum_apply, map_sum]
    exact continuous_finset_sum _ (fun j _ => (f j).joint z i)

end Family

variable (B) (k : B.Kernel) (e : Point)

def oriented (a b : B.Form) : Family B :=
  Family.total fun i => B.bilocal (B.momenta a i) (k.act (B.momenta b) i)

def label : Wide B.Form → Family B
  | .inl a => B.localFamily a
  | .inr (a,b) => (B.oriented k a b).mean (B.oriented k b a)

def wide : Calculus B.Config (Wide B.Form) (Fields J) (Fields J) where
  pair := pairing
  separates := pairing_separates
  vary := B.move
  start := B.start
  value z a := (B.label k a).value e z
  momentum z a := (B.label k a).mom e z
  hessian z a := (B.label k a).hess e z
  dval z v a := (B.label k a).first e z v
  dmom z v a := (B.label k a).second e z v
  symm z a := (B.label k a).symm e z

theorem oriented_value (z : B.Config) (a b : B.Form) :
    (B.oriented k a b).value e z = splitPair e (B.mom z a) (k.A z (B.mom z b)) := by
  rw [show B.mom z b = B.atPoint z (B.momenta b) from rfl, ← k.read]
  rfl

theorem wide_left (z : B.Config) (a : B.Form) :
    (B.wide k e).value z (.inl a) = B.calculus.value z a := rfl

theorem wide_right (z : B.Config) (a b : B.Form) :
    (B.wide k e).value z (.inr (a,b)) =
      (splitPair e (B.mom z a) (k.A z (B.mom z b)) +
        splitPair e (B.mom z b) (k.A z (B.mom z a))) / 2 := by
  rw [← B.oriented_value k e, ← B.oriented_value k e]
  rfl

theorem wide_action (z : B.Config) (V : B.Form) (F : Poly B.Form) :
    (B.wide k e).val z (liftH V F) = B.splitH z k V F e :=
  ev_liftH B z k V F e ((B.wide k e).value z) (B.wide_left k e z) (B.wide_right k e z)

theorem wide_zero (V : B.Form) (z : B.Config) (a : Wide B.Form) :
    (B.wide k 0).value z a = B.calculus.value z (compress (B.normal k V).N a) := by
  rcases a with a | ⟨a,b⟩
  · rfl
  · rw [wide_right, compress_inr]
    exact split_gamma B z k V a b

theorem wide_eval_zero (V : B.Form) (z : B.Config) (F : Poly (Wide B.Form)) :
    (B.wide k 0).val z F = B.calculus.val z (relabel (compress (B.normal k V).N) F) := by
  rw [Calculus.val, Calculus.val, ev_relabel]
  exact congrArg (fun f => ev f F) (funext (B.wide_zero k V z))

theorem wide_grad_zero (V : B.Form) (z : B.Config) (F : Poly (Wide B.Form)) :
    (B.wide k 0).grad z F = B.calculus.grad z (relabel (compress (B.normal k V).N) F) := by
  apply sub_eq_zero.mp
  apply pairing_separates
  intro v
  rw [map_sub, LinearMap.sub_apply]
  have h := (B.wide k 0).first z v F
  simp_rw [B.wide_eval_zero k V] at h
  exact sub_eq_zero.mpr (h.unique (B.calculus.first z v _))

theorem wide_contact (z : B.Config) (F : Poly (Wide B.Form)) :
    GraphContact e ((B.wide k e).diagonal z F) := by
  induction F with
  | lit => exact GraphContact.zero
  | atom a => exact (B.label k a).graph e z
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact (a.smul _).add (b.smul _)

theorem wide_disjoint (z : B.Config) (F : Poly (Wide B.Form))
    {v w : Fields J} (h : GraphSeparated e v w) :
    pairing ((B.wide k e).secondMap z F v) w = pairing ((B.wide k e).mixed z F v) w := by
  rw [Calculus.secondMap, LinearMap.add_apply, map_add, LinearMap.add_apply,
    (B.wide_contact k e z F).separated h, zero_add]

#print axioms Family.mean
#print axioms Family.total
#print axioms wide
#print axioms wide_action
#print axioms wide_eval_zero
#print axioms wide_grad_zero
#print axioms wide_contact
#print axioms wide_disjoint
end Wheeler.Region
