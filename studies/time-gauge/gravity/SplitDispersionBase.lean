import SplitFlatPair
import SplitFlatDegree

/-! # Axial metric profiles and the second derivative slot of the normal -/
noncomputable section
namespace ADM.Split.Dispersion
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat FlatPair
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
variable {n : ℕ}

/-- The metric profile depends only on the coordinate along axis zero. -/
def Axial (u : Cell n → ℝ) : Prop := ∀ x y : Cell n, x 0 = y 0 → u x = u y

/-- A transverse traceless metric perturbation and its conjugate momentum. -/
def direction (u v : Cell n → ℝ) : Raw n :=
  fun a => (if a.2.2 then v a.1 / 2 else u a.1) * pol a.2.1.1 a.2.1.2

theorem Axial.difference {u : Cell n → ℝ} (h : Axial u) (r : Radius) (i : I) :
    Axial (FlatPair.difference r i u) := by
  intro x y he
  unfold FlatPair.difference
  rw [h (x + rot n (arm i r n)) (y + rot n (arm i r n)) (by simp [he]),
    h (x + rot n (-arm i r n)) (y + rot n (-arm i r n)) (by simp [he])]

theorem Axial.off {u : Cell n → ℝ} (h : Axial u) (r : Radius) {i : I} (hi : i ≠ 0)
    (x : Cell n) : FlatPair.difference r i u x = 0 := by
  unfold FlatPair.difference
  rw [h (x + rot n (arm i r n)) (x + rot n (-arm i r n)) (by simp [rot,arm,hi])]
  rw [sub_self,mul_zero]

abbrev Second := I → I → Tensor E

local infixl:65 " +ₑ " => Expr.add
local infixl:65 " -ₑ " => Expr.sub
local infixl:70 " *ₑ " => Expr.mul

def firstWith (L : Second) (a : I) : Connection E := fun l i j =>
  Expr.coeff (half R) *ₑ (L a i l j +ₑ L a j l i -ₑ L a l i j)

def gammaWith (L : Second) (a : I) : Connection E := fun k i j =>
  Expr.total fun l => cofE k l *ₑ (deltaE *ₑ firstWith L a l i j -ₑ
    (Expr.total fun u => dq r1 a l u *ₑ gammaE r2 u i j))

def ricciWith (L : Second) : Tensor E := fun i j =>
  Expr.total fun k => gammaWith L k k i j +ₑ
    (Expr.total fun l => gammaE r1 l k l) *ₑ gammaE r2 k i j -ₑ
    (Expr.total fun l => gammaE r1 k i l *ₑ gammaE r2 l k j) -ₑ gammaWith L i k j k

def potentialWith (L : Second) : E := .sub (.coeff 0) (pairE cofE (ricciWith L))

/-- Only the second metric derivative expression varies. -/
def normalWith (L : Second) : E := .mul (.coeff 1) (.add kinetic (potentialWith L))

theorem normalWith_ddq : normalWith ddq = normal 1 := rfl

/-- Evaluation required of a second derivative stencil along the chosen affine line. -/
def SecondAlong (L : Second) (u v J : Cell n → ℝ) : Prop :=
  ∀ (x : Cell n) (t : ℝ) (a b i j : I),
    read (line (diagStep n) (direction u v) t) x (L a b i j) =
      (if a = 0 ∧ b = 0 then t * J x else 0) * pol i j

#print axioms Axial
#print axioms direction
#print axioms Axial.difference
#print axioms Axial.off
#print axioms Second
#print axioms firstWith
#print axioms gammaWith
#print axioms ricciWith
#print axioms potentialWith
#print axioms normalWith
#print axioms normalWith_ddq
#print axioms SecondAlong
end ADM.Split.Dispersion
