import SplitContact

/-! # The smooth two-point kernel of the mixed Hessian

At fixed z, x and output component i, the row is a smooth periodic
covector field in y. Testing it in the input variable gives the value
of the mixed Hessian at x. This identifies the kernel as a function,
including its values on the diagonal.
-/
noncomputable section
namespace Wheeler.Region
open TorusSpace
open scoped ContDiff
variable {J : Type} [Fintype J] [DecidableEq J] (B : Region J) (z : B.Config)
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000

def mixedRow : Poly B.Form → Point → J → Fields J
  | .lit _, _, _ => 0
  | .atom _, _, _ => 0
  | .add F G, x, i => mixedRow F x i + mixedRow G x i
  | .mul F G, x, i =>
    B.calculus.val z G • mixedRow F x i + B.calculus.val z F • mixedRow G x i +
    (eval x (B.calculus.grad z F i) • B.calculus.grad z G +
      eval x (B.calculus.grad z G i) • B.calculus.grad z F)

theorem row_action (F : Poly B.Form) (x : Point) (i : J) (v : Fields J) :
    pairing (B.mixedRow z F x i) v = eval x (B.calculus.mixed z F v i) := by
  induction F with
  | lit | atom =>
    simp only [mixedRow, Calculus.mixed, map_zero, LinearMap.zero_apply, Pi.zero_apply]
  | add F G a b =>
    simp only [mixedRow, Calculus.mixed, map_add, LinearMap.add_apply, Pi.add_apply, a, b]
  | mul F G a b =>
    simp only [mixedRow, Calculus.mixed, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, a, b]
    change _ = _ + (pairing (B.calculus.grad z F) v * _ + pairing (B.calculus.grad z G) v * _)
    ring

def mixedKernel (F : Poly B.Form) (x : Point) (i : J) (y : Point) (j : J) :=
  eval y (B.mixedRow z F x i j)

theorem kernel_symmetric (F : Poly B.Form) (x : Point) (i : J) (y : Point) (j : J) :
    B.mixedKernel z F x i y j = B.mixedKernel z F y j x i := by
  unfold mixedKernel
  induction F with
  | lit | atom => simp [mixedRow]
  | add F G a b => simp only [mixedRow, Pi.add_apply, map_add, a, b]
  | mul F G a b =>
    simp only [mixedRow, Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul, a, b]
    ring

/-- Acting on the second argument only requires a real-linear map of
smooth fields to smooth fields. The kernel is a finite sum of products
of smooth periodic functions of x and y. -/
def contracted (A : Module.End ℝ (Fields J)) (F : Poly B.Form)
    (x : Point) (i : J) (y : Point) (j : J) :=
  eval y (A (B.mixedRow z F x i) j)

theorem contracted_smooth (A : Module.End ℝ (Fields J)) (F : Poly B.Form) (i j : J) :
    ContDiff ℝ ∞ (fun p : Point × Point => B.contracted z A F p.1 i p.2 j) := by
  unfold contracted
  induction F with
  | lit | atom =>
    simp only [mixedRow, map_zero, Pi.zero_apply]
    exact contDiff_const
  | add F G a b =>
    simp only [mixedRow, map_add, Pi.add_apply]
    exact a.add b
  | mul F G a b =>
    simp only [mixedRow, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((contDiff_const.mul a).add (contDiff_const.mul b)).add
      ((((smooth _).comp contDiff_fst).mul ((smooth _).comp contDiff_snd)).add
        (((smooth _).comp contDiff_fst).mul ((smooth _).comp contDiff_snd)))

theorem kernel_smooth (F : Poly B.Form) (i j : J) :
    ContDiff ℝ ∞ (fun p : Point × Point => B.mixedKernel z F p.1 i p.2 j) :=
  B.contracted_smooth z LinearMap.id F i j

theorem row_periodic (F : Poly B.Form) (i : J) (a : Fin 3) :
    Function.Periodic (fun x => B.mixedRow z F x i) ((2 * Real.pi) • axis a) := by
  intro x
  apply sub_eq_zero.mp
  apply pairing_separates
  intro v
  rw [map_sub, LinearMap.sub_apply, row_action, row_action]
  exact sub_eq_zero.mpr (periodic _ a x)

theorem contracted_periodic (A : Module.End ℝ (Fields J)) (F : Poly B.Form) (i j : J)
    (a : Fin 3) (x y : Point) :
    B.contracted z A F (x + (2 * Real.pi) • axis a) i y j = B.contracted z A F x i y j ∧
    B.contracted z A F x i (y + (2 * Real.pi) • axis a) j = B.contracted z A F x i y j := by
  unfold contracted
  exact ⟨congrArg (fun r => eval y (A r j)) (B.row_periodic z F i a x), periodic _ a y⟩

/-- A kernel K represents a map T if pairing its (x,i)-th row with
any variation v gives component i of T(v) at x. -/
def Represents (T : Module.End ℝ (Fields J)) (K : Point → J → Fields J) : Prop :=
  ∀ x i v, pairing (K x i) v = eval x (T v i)

theorem mixed_represents (F : Poly B.Form) :
    Represents (B.calculus.mixed z F) (B.mixedRow z F) := B.row_action z F

theorem row_eq {F G : Poly B.Form} (he : ∀ q, B.calculus.val q F = B.calculus.val q G) :
    B.mixedRow z F = B.mixedRow z G := by
  funext x i
  apply sub_eq_zero.mp
  apply pairing_separates
  intro v
  rw [map_sub, LinearMap.sub_apply, row_action, row_action, B.locality.mixed_eq he z, sub_self]

#print axioms row_action
#print axioms kernel_symmetric
#print axioms contracted_smooth
#print axioms kernel_smooth
#print axioms contracted_periodic
#print axioms mixed_represents
#print axioms row_eq
end Wheeler.Region
