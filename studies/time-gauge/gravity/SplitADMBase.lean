import SplitLimitSymbol
import ADMFields

/-!
Concrete leaf syntax in the periodic stencil language. Nine unconstrained
pairs are symmetrized by the same projection on coordinates and momenta.
All offsets and differences below the normal and shift act on raw fields.
-/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

abbrev Slot := I × I
abbrev E := Expr (Slot × Bool)
abbrev Data := Slot × Bool → R

local infixl:65 " +ₑ " => Expr.add
local infixl:65 " -ₑ " => Expr.sub
local infixl:70 " *ₑ " => Expr.mul

def r1 := Radius.fixed 1 (by decide)
def r2 := Radius.fixed 2 (by decide)
def eight := Near.fixed (fun i => if i = 0 then 8 else 0)

def symField (L : E → E) (b : Bool) (i j : I) : E :=
  .mul (.coeff (half R)) (L (.field ((i,j),b)) +ₑ L (.field ((j,i),b)))

def q : Tensor E := symField id false
def p : Tensor E := symField id true
def dq (r : Radius) (a : I) : Tensor E := symField (.step (.diff a r)) false
def ddq (a b : I) : Tensor E :=
  symField (fun u => .step (.diff a r1) (.step (.diff b r1) u)) false

def moved : Tensor E := symField (.step (.move eight)) false
def movedD (a : I) : Tensor E :=
  symField (fun u => .step (.move eight) (.step (.diff a r1) u)) false

def deltaE : E :=
  q 0 0 *ₑ (q 1 1 *ₑ q 2 2 -ₑ q 1 2 *ₑ q 2 1) -ₑ
  q 0 1 *ₑ (q 1 0 *ₑ q 2 2 -ₑ q 1 2 *ₑ q 2 0) +ₑ
  q 0 2 *ₑ (q 1 0 *ₑ q 2 1 -ₑ q 1 1 *ₑ q 2 0)

def cofE : Tensor E :=
  ![![q 1 1 *ₑ q 2 2 -ₑ q 1 2 *ₑ q 2 1, q 1 2 *ₑ q 2 0 -ₑ q 1 0 *ₑ q 2 2,
      q 1 0 *ₑ q 2 1 -ₑ q 1 1 *ₑ q 2 0],
    ![q 0 2 *ₑ q 2 1 -ₑ q 0 1 *ₑ q 2 2, q 0 0 *ₑ q 2 2 -ₑ q 0 2 *ₑ q 2 0,
      q 0 1 *ₑ q 2 0 -ₑ q 0 0 *ₑ q 2 1],
    ![q 0 1 *ₑ q 1 2 -ₑ q 0 2 *ₑ q 1 1, q 0 2 *ₑ q 1 0 -ₑ q 0 0 *ₑ q 1 2,
      q 0 0 *ₑ q 1 1 -ₑ q 0 1 *ₑ q 1 0]]

def pairE (A B : Tensor E) : E := Expr.total fun i => Expr.total fun j => A i j *ₑ B i j

def loweredE : Tensor E := fun i j =>
  Expr.total fun k => q i k *ₑ (Expr.total fun l => q j l *ₑ p k l)

def kinetic : E :=
  deltaE *ₑ deltaE *ₑ
    (pairE p loweredE -ₑ Expr.coeff (half R) *ₑ (pairE q p *ₑ pairE q p))

def firstE (r : Radius) : Connection E := fun l i j =>
  Expr.coeff (half R) *ₑ (dq r i l j +ₑ dq r j l i -ₑ dq r l i j)

def firstDE (a : I) : Connection E := fun l i j =>
  Expr.coeff (half R) *ₑ (ddq a i l j +ₑ ddq a j l i -ₑ ddq a l i j)

def gammaE (r : Radius) : Connection E := fun k i j =>
  Expr.total fun l => cofE k l *ₑ firstE r l i j

/-- Polynomial representing determinant squared times the derivative of
the Christoffel symbol. The two first derivatives use distinct radii. -/
def gammaDE (a : I) : Connection E := fun k i j =>
  Expr.total fun l => cofE k l *ₑ (deltaE *ₑ firstDE a l i j -ₑ
    (Expr.total fun u => dq r1 a l u *ₑ gammaE r2 u i j))

def ricciE : Tensor E := fun i j =>
  Expr.total fun k => gammaDE k k i j +ₑ
    (Expr.total fun l => gammaE r1 l k l) *ₑ gammaE r2 k i j -ₑ
    (Expr.total fun l => gammaE r1 k i l *ₑ gammaE r2 l k j) -ₑ gammaDE i k j k

def potential : E := .sub (.coeff 0) (pairE cofE ricciE)

def normal (f : R) : E := .mul (.coeff f) (.add kinetic potential)

def shift (X : Vec R) : E :=
  pairE p (fun i j => Expr.total fun k =>
    Expr.coeff (X k) *ₑ movedD k i j +ₑ moved k j *ₑ Expr.coeff (chart.d i (X k)) +ₑ
    moved i k *ₑ Expr.coeff (chart.d j (X k)))

def betaE (f g : R) (k : I) : E :=
  (deltaE *ₑ deltaE) *ₑ (deltaE *ₑ deltaE) *ₑ
    (Expr.total fun l => cofE k l *ₑ Expr.coeff (f * chart.d l g - g * chart.d l f))

/-- The derivative of the shift acts on the entire field-dependent expression. -/
def betaShift (f g : R) : E :=
  pairE p (fun i j => Expr.total fun k =>
    betaE f g k *ₑ movedD k i j +ₑ moved k j *ₑ Expr.step (.diff i r1) (betaE f g k) +ₑ
    moved i k *ₑ Expr.step (.diff j r1) (betaE f g k))

def lapseRate (X : Vec R) (f : R) : R := chart.dir X f - 5 * chart.div X * f

end ADM.SplitADM


#print axioms ADM.SplitADM.normal
#print axioms ADM.SplitADM.shift
#print axioms ADM.SplitADM.betaShift
