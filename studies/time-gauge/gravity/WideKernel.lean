import SplitWide
import GraphZero

/-! # The regular kernel on the enlarged domain

The full Hessian, tested off the three possible contact graphs,
determines a regular part modulo graph contacts. Its smooth integral
rows are independent of the label expression. At zero inner separation
these are exactly the original mixed rows after compression.
-/
noncomputable section
namespace Wheeler.Region
open TorusSpace Poly
open scoped ContDiff
variable {J : Type} [Fintype J] [DecidableEq J]
    (B : Region J) (k : B.Kernel) (e : Point) (z : B.Config)
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 700000

def wideRow : Poly (Wide B.Form) → Point → J → Fields J
  | .lit _, _, _ => 0
  | .atom _, _, _ => 0
  | .add F G, x, i => wideRow F x i + wideRow G x i
  | .mul F G, x, i =>
    (B.wide k e).val z G • wideRow F x i + (B.wide k e).val z F • wideRow G x i +
    (eval x ((B.wide k e).grad z F i) • (B.wide k e).grad z G +
      eval x ((B.wide k e).grad z G i) • (B.wide k e).grad z F)

theorem wideRow_action (F : Poly (Wide B.Form)) (x : Point) (i : J) (v : Fields J) :
    pairing (B.wideRow k e z F x i) v = eval x ((B.wide k e).mixed z F v i) := by
  induction F with
  | lit | atom =>
    simp only [wideRow, Calculus.mixed, map_zero, LinearMap.zero_apply, Pi.zero_apply]
  | add F G a b =>
    simp only [wideRow, Calculus.mixed, map_add, LinearMap.add_apply, Pi.add_apply, a, b]
  | mul F G a b =>
    simp only [wideRow, Calculus.mixed, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, a, b]
    change _ = _ + (pairing ((B.wide k e).grad z F) v * _ + pairing ((B.wide k e).grad z G) v * _)
    ring

def wideKernel (F : Poly (Wide B.Form)) (x : Point) (i : J) (y : Point) (j : J) :=
  eval y (B.wideRow k e z F x i j)

theorem wide_represents (F : Poly (Wide B.Form)) :
    Represents ((B.wide k e).mixed z F) (B.wideRow k e z F) := B.wideRow_action k e z F

theorem wide_unique (F : Poly (Wide B.Form))
    {T : Module.End ℝ (Fields J)} {K : Point → J → Fields J} (h : Represents T K)
    (hl : GraphContact e ((B.wide k e).secondMap z F - T)) :
    K = B.wideRow k e z F ∧ T = (B.wide k e).mixed z F := by
  have h' := (B.wide_contact k e z F).sub hl
  rw [Calculus.secondMap, show ∀ a b c : Module.End ℝ (Fields J),
        a - (a+b-c) = c-b from by intros; abel] at h'
  exact h'.unique h (B.wide_represents k e z F)

theorem wideRow_eq {F G : Poly (Wide B.Form)}
    (he : ∀ q, (B.wide k e).val q F = (B.wide k e).val q G) :
    B.wideRow k e z F = B.wideRow k e z G := by
  refine (B.wide_unique k e z G (B.wide_represents k e z F) ?_).1
  rw [← (B.wide k e).second_eq he z, Calculus.secondMap,
    show ∀ a b : Module.End ℝ (Fields J), a + b - b = a from by intros; abel]
  exact B.wide_contact k e z F

theorem wideRow_zero (V : B.Form) (F : Poly (Wide B.Form)) :
    B.wideRow k 0 z F = B.mixedRow z (relabel (compress (B.normal k V).N) F) := by
  induction F with
  | lit | atom => rfl
  | add F G a b =>
    funext x i
    rw [wideRow, relabel_add, mixedRow, a, b]
  | mul F G a b =>
    funext x i
    simp only [wideRow, relabel_mul, mixedRow, B.wide_eval_zero k V, B.wide_grad_zero k V,
      a, b]

theorem wide_eval_inl (F : Poly B.Form) :
    (B.wide k e).val z (relabel Sum.inl F) = B.calculus.val z F := by
  rw [Calculus.val, Calculus.val, ev_relabel]
  rfl

theorem wide_grad_inl (F : Poly B.Form) :
    (B.wide k e).grad z (relabel Sum.inl F) = B.calculus.grad z F := by
  induction F with
  | lit | atom => rfl
  | add F G a b => rw [relabel_add, Calculus.grad, Calculus.grad, a, b]
  | mul F G a b =>
    rw [relabel_mul, Calculus.grad, Calculus.grad, a, b, wide_eval_inl, wide_eval_inl]

theorem wideRow_inl (F : Poly B.Form) :
    B.wideRow k e z (relabel Sum.inl F) = B.mixedRow z F := by
  induction F with
  | lit | atom => rfl
  | add F G a b =>
    funext x i
    rw [relabel_add, wideRow, mixedRow, a, b]
  | mul F G a b =>
    funext x i
    simp only [relabel_mul, wideRow, mixedRow, wide_eval_inl, wide_grad_inl, a, b]

theorem wideValue_cont (F : Poly (Wide B.Form)) :
    Continuous (fun d => (B.wide k d).val z F) := by
  induction F with
  | lit => exact continuous_const
  | atom a => exact (B.label k a).cont z
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem wideGrad_joint (F : Poly (Wide B.Form)) (i : J) :
    Continuous (fun p : Point × Point => eval p.2 ((B.wide k p.1).grad z F i)) := by
  induction F with
  | lit =>
    simp only [Calculus.grad, Pi.zero_apply, map_zero]
    exact continuous_const
  | atom a => exact (B.label k a).joint z i
  | add _ _ a b =>
    simp only [Calculus.grad, Pi.add_apply, map_add]
    exact a.add b
  | mul F G a b =>
    simp only [Calculus.grad, Pi.add_apply, map_add, Pi.smul_apply, map_smul, smul_eq_mul]
    exact (((B.wideValue_cont k z G).comp continuous_fst).mul a).add
      (((B.wideValue_cont k z F).comp continuous_fst).mul b)

#print axioms wide_represents
#print axioms wide_unique
#print axioms wideRow_eq
#print axioms wideRow_zero
#print axioms wideRow_inl
#print axioms wideValue_cont
#print axioms wideGrad_joint
end Wheeler.Region
