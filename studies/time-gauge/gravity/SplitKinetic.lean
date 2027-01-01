import SplitPaths

/-! # Point-split kinetic term on polynomials of local integrals

For each component we contract the row of the smooth two-point
Hessian with the kinetic map in its second variable, evaluate at
(x,x+d), and integrate x over a period cell. Both orderings of a
pair of factors contribute before the limit.
-/
noncomputable section
namespace Wheeler
open TorusSpace Filter
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000

variable {J : Type} [Fintype J]

def splitPair (d : Point) (p r : Fields J) :=
  ∑ i, avg (p i * translate d (r i))

@[simp] theorem splitPair_zero (p r : Fields J) : splitPair 0 p r = pairing p r := by
  simp only [splitPair, pairing_def, translate_zero]

namespace Region
variable [DecidableEq J] (B : Region J) (z : B.Config) (k : B.Kernel)

def splitField (F : Poly B.Form) (d : Point) (i : J) : R :=
  ⟨fun x => B.contracted z (k.A z) F x i (x+d) i,
    (B.contracted_smooth z (k.A z) F i i).comp
      (contDiff_id.prodMk (contDiff_id.add contDiff_const)), by
    intro a x
    dsimp only
    rw [add_right_comm x _ d]
    exact ((B.contracted_periodic z (k.A z) F i i a x _).1).trans
      (B.contracted_periodic z (k.A z) F i i a x (x+d)).2⟩

theorem splitField_eval (F : Poly B.Form) (d x : Point) (i : J) :
    eval x (B.splitField z k F d i) = eval (x+d) (k.A z (B.mixedRow z F x i) i) := rfl

def splitKinetic (F : Poly B.Form) (d : Point) :=
  ∑ i, avg (B.splitField z k F d i)

theorem split_congr {F G : Poly B.Form}
    (h : ∀ q, B.calculus.val q F = B.calculus.val q G) :
    B.splitKinetic z k F = B.splitKinetic z k G := by
  funext d
  unfold splitKinetic
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg avg
  apply eval_ext
  intro x
  rw [splitField_eval, splitField_eval, B.row_eq z h]

theorem continuous_split (F : Poly B.Form) : Continuous (B.splitKinetic z k F) := by
  unfold splitKinetic
  apply continuous_finset_sum
  intro i _
  apply continuous_avg
  exact (B.contracted_smooth z (k.A z) F i i).continuous.comp
    (continuous_snd.prodMk (continuous_snd.add continuous_fst))

@[simp] theorem split_lit (a : ℝ) (d : Point) : B.splitKinetic z k (.lit a) d = 0 := by
  have h (i : J) : B.splitField z k (.lit a) d i = 0 :=
    eval_ext fun x => by rw [splitField_eval, mixedRow, map_zero, Pi.zero_apply, map_zero, map_zero]
  simp only [splitKinetic, h, map_zero, Finset.sum_const_zero]

@[simp] theorem split_atom (a : B.Form) (d : Point) : B.splitKinetic z k (.atom a) d = 0 := by
  have h (i : J) : B.splitField z k (.atom a) d i = 0 :=
    eval_ext fun x => by rw [splitField_eval, mixedRow, map_zero, Pi.zero_apply, map_zero, map_zero]
  simp only [splitKinetic, h, map_zero, Finset.sum_const_zero]

theorem split_add (F G : Poly B.Form) (d : Point) :
    B.splitKinetic z k (.add F G) d = B.splitKinetic z k F d + B.splitKinetic z k G d := by
  have h (i : J) : B.splitField z k (.add F G) d i =
      B.splitField z k F d i + B.splitField z k G d i := by
    apply eval_ext
    intro x
    simp only [splitField_eval, mixedRow, map_add, Pi.add_apply]
  simp only [splitKinetic, h, map_add, Finset.sum_add_distrib]

theorem split_mul (F G : Poly B.Form) (d : Point) :
    B.splitKinetic z k (.mul F G) d =
      B.calculus.val z G * B.splitKinetic z k F d +
      B.calculus.val z F * B.splitKinetic z k G d +
      (splitPair d (B.calculus.grad z F) (k.A z (B.calculus.grad z G)) +
        splitPair d (B.calculus.grad z G) (k.A z (B.calculus.grad z F))) := by
  have h (i : J) : B.splitField z k (.mul F G) d i =
      B.calculus.val z G • B.splitField z k F d i +
      B.calculus.val z F • B.splitField z k G d i +
      (B.calculus.grad z F i * translate d (k.A z (B.calculus.grad z G) i) +
        B.calculus.grad z G i * translate d (k.A z (B.calculus.grad z F) i)) := by
    apply eval_ext
    intro x
    simp only [splitField_eval, mixedRow, map_add, Pi.add_apply, map_smul,
      Pi.smul_apply, smul_eq_mul, map_mul, eval_translate]
  simp only [splitKinetic, h, map_add, map_smul, smul_eq_mul, splitPair,
    Finset.sum_add_distrib, ← Finset.mul_sum]

theorem split_two (a b : B.Form) (d : Point) :
    B.splitKinetic z k (.mul (.atom a) (.atom b)) d =
      splitPair d (B.mom z a) (k.A z (B.mom z b)) +
      splitPair d (B.mom z b) (k.A z (B.mom z a)) := by
  rw [split_mul, split_atom, split_atom, mul_zero, mul_zero, zero_add, zero_add]
  rfl

variable (U : B.Form)

theorem split_zero (F : Poly B.Form) :
    B.splitKinetic z k F 0 = Poly.ev (B.calculus.value z) (Poly.kin (B.normal k U).N F) := by
  induction F with
  | lit => rw [split_lit, Poly.ev_kin_lit]
  | atom => rw [split_atom, Poly.ev_kin_atom]
  | add _ _ a b => rw [split_add, Poly.ev_kin_add, a, b]
  | mul F G a b =>
    rw [split_mul, Poly.ev_kin_mul, a, b, splitPair_zero, splitPair_zero,
      k.sym z (B.calculus.grad z G), ((B.normal k U).sym z).gamma_value]
    simp only [normal_A, Calculus.val]
    rw [show B.calculus.pair = pairing (J := J) from rfl]
    ring

theorem split_limit (F : Poly B.Form) :
    Tendsto (B.splitKinetic z k F) (𝓝[≠] (0 : Point))
      (𝓝 (Poly.ev (B.calculus.value z) (Poly.kin (B.normal k U).N F))) := by
  rw [← split_zero]
  exact (B.continuous_split z k F).continuousAt.continuousWithinAt

theorem split_axis (F : Poly B.Form) (i : Fin 3) :
    Tendsto (fun t : ℝ => B.splitKinetic z k F (t • axis i)) (𝓝[≠] 0)
      (𝓝 (Poly.ev (B.calculus.value z) (Poly.kin (B.normal k U).N F))) :=
  (B.split_limit z k U F).comp (punctured_axis i)

#print axioms splitField_eval
#print axioms split_congr
#print axioms continuous_split
#print axioms split_mul
#print axioms split_two
#print axioms split_zero
#print axioms split_limit
#print axioms split_axis
end Region
end Wheeler
