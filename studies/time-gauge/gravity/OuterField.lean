import WideKernel

/-! # Contracting the bilocal calculus off its three contact graphs

The pair of displacements is ordered (inner, outer). At (e,d) the
regular Hessian row is computed in the calculus at e, then contracted
at (x,x+d) with the outer kinetic symbol. Defining the pullback
recursively keeps it in the smooth periodic field algebra.
-/
noncomputable section
namespace Wheeler.Region
open TorusSpace Poly
variable {J : Type} [Fintype J] [DecidableEq J] (B : Region J) (k l : B.Kernel)
  (z : B.Config)
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 700000

def outerField : Poly (Wide B.Form) → Point × Point → J → R
  | .lit _, _, _ => 0
  | .atom _, _, _ => 0
  | .add F G, p, i => outerField F p i + outerField G p i
  | .mul F G, p, i =>
    let C := B.wide k p.1
    C.val z G • outerField F p i + C.val z F • outerField G p i +
    (C.grad z F i * translate p.2 (l.A z (C.grad z G) i) +
      C.grad z G i * translate p.2 (l.A z (C.grad z F) i))

theorem outer_eval (F : Poly (Wide B.Form)) (p : Point × Point) (i : J) (x : Point) :
    eval x (B.outerField k l z F p i) =
      eval (x+p.2) (l.A z (B.wideRow k p.1 z F x i) i) := by
  induction F with
  | lit | atom => simp only [outerField, wideRow, map_zero, Pi.zero_apply]
  | add F G a b => simp only [outerField, wideRow, map_add, Pi.add_apply, a, b]
  | mul F G a b =>
    simp only [outerField, wideRow, map_add, Pi.add_apply, map_mul, eval_translate,
      Pi.smul_apply, map_smul, smul_eq_mul, a, b]

/-- The outer symbol preserves jointly continuous families of smooth
fields parameterized by the inner separation. For ADM this follows
from its finite matrix of pointwise coefficients. -/
def JointAction (A : Module.End ℝ (Fields J)) : Prop :=
  ∀ f : Point → Fields J,
    (∀ i, Continuous (fun y : Point × Point => eval y.2 (f y.1 i))) →
    ∀ i, Continuous (fun y : Point × Point => eval y.2 (A (f y.1) i))

theorem wideApplied_cont (h : JointAction (l.A z)) (F : Poly (Wide B.Form)) (i : J) :
    Continuous (fun y : (Point × Point) × Point =>
      eval (y.2+y.1.2) (l.A z ((B.wide k y.1.1).grad z F) i)) :=
  (h (fun e => (B.wide k e).grad z F) (B.wideGrad_joint k z F) i).comp
    ((continuous_fst.fst).prodMk (continuous_snd.add continuous_fst.snd))

theorem outer_joint (h : JointAction (l.A z)) (F : Poly (Wide B.Form)) (i : J) :
    Continuous (fun p : (Point × Point) × Point => eval p.2 (B.outerField k l z F p.1 i)) := by
  induction F with
  | lit | atom =>
    simp only [outerField, map_zero]
    exact continuous_const
  | add F G a b =>
    simp only [outerField, map_add]
    exact a.add b
  | mul F G a b =>
    have v (f : Poly (Wide B.Form)) : Continuous (fun p : (Point × Point) × Point =>
        (B.wide k p.1.1).val z f) :=
      (B.wideValue_cont k z f).comp continuous_fst.fst
    have g (f : Poly (Wide B.Form)) : Continuous (fun p : (Point × Point) × Point =>
        eval p.2 ((B.wide k p.1.1).grad z f i)) :=
      (B.wideGrad_joint k z f i).comp (continuous_fst.fst.prodMk continuous_snd)
    simp only [outerField, map_add, map_mul, map_smul, smul_eq_mul, eval_translate]
    exact (((v G).mul a).add ((v F).mul b)).add
      (((g F).mul (B.wideApplied_cont k l z h G i)).add
       ((g G).mul (B.wideApplied_cont k l z h F i)))

def outerKin (F : Poly (Wide B.Form)) (p : Point × Point) :=
  ∑ i, avg (B.outerField k l z F p i)

theorem outerKin_cont (h : JointAction (l.A z)) (F : Poly (Wide B.Form)) :
    Continuous (B.outerKin k l z F) :=
  continuous_finset_sum _ (fun i _ => continuous_avg _ (B.outer_joint k l z h F i))

theorem outerKin_congr {F G : Poly (Wide B.Form)} (p : Point × Point)
    (he : ∀ q, (B.wide k p.1).val q F = (B.wide k p.1).val q G) :
    B.outerKin k l z F p = B.outerKin k l z G p := by
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg avg
  apply eval_ext
  intro x
  rw [outer_eval, outer_eval, B.wideRow_eq k p.1 z he]

theorem outerKin_zero (V : B.Form) (F : Poly (Wide B.Form)) (d : Point) :
    B.outerKin k l z F (0,d) =
      B.splitKinetic z l (relabel (compress (B.normal k V).N) F) d := by
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg avg
  apply eval_ext
  intro x
  rw [outer_eval, splitField_eval]
  simp only [B.wideRow_zero k z V]

theorem outerKin_inl (F : Poly B.Form) (p : Point × Point) :
    B.outerKin k l z (relabel Sum.inl F) p = B.splitKinetic z l F p.2 := by
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg avg
  apply eval_ext
  intro x
  rw [outer_eval, splitField_eval, wideRow_inl]

#print axioms outer_eval
#print axioms outer_joint
#print axioms outerKin_cont
#print axioms outerKin_congr
#print axioms outerKin_zero
#print axioms outerKin_inl
end Wheeler.Region
