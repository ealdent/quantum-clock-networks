import SplitADMGeometry
import SplitLimitRealize

/-! Continuum interpretation of the concrete stencils and symmetric fields. -/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def project (M : Tensor R) : Tensor R := half R • (M + transpose M)
def raw (x : Data) (b : Bool) : Tensor R := fun i j => x ((i,j),b)
def metric (x : Data) := project (raw x false)
def momentum (x : Data) := project (raw x true)

theorem project_at (M : Tensor R) (i j : I) :
    project M i j = half R * (M i j + M j i) := rfl

theorem project_sym (M : Tensor R) : Sym (project M) := by
  intro i j
  rw [project_at, project_at, add_comm]

theorem project_eq {M : Tensor R} (h : Sym M) : project M = M := by
  funext i j
  rw [project_at, h j i, ← two_mul, ← mul_assoc, mul_comm (half R), two_half, one_mul]

theorem metric_sym (x : Data) : Sym (metric x) := project_sym _
theorem momentum_sym (x : Data) : Sym (momentum x) := project_sym _

def val (x : Data) (e : E) := e.value torusModel x

section Read
variable (x : Data)

private theorem lit (f : R) : val x (.coeff f) = f := rfl
private theorem plus (u v : E) : val x (.add u v) = val x u + val x v := rfl
private theorem minus (u v : E) : val x (.sub u v) = val x u - val x v := rfl
private theorem prod (u v : E) : val x (.mul u v) = val x u * val x v := rfl
private theorem sum (f : I → E) : val x (Expr.total f) = ∑ i, val x (f i) :=
  Expr.value_total torusModel x f
private theorem diff (a : I) (r : Radius) (u : E) :
    val x (.step (.diff a r) u) = chart.d a (val x u) := rfl

theorem val_q (i j : I) : val x (q i j) = metric x i j := rfl
theorem val_p (i j : I) : val x (p i j) = momentum x i j := rfl
theorem val_moved (i j : I) : val x (moved i j) = metric x i j := rfl

theorem val_dq (r : Radius) (a i j : I) :
    val x (dq r a i j) = chart.d a (metric x i j) := by
  change half R * (chart.d a (raw x false i j) + chart.d a (raw x false j i)) =
    chart.d a (half R * (raw x false i j + raw x false j i))
  rw [Derivation.leibniz, d_half, map_add, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

theorem val_ddq (a b i j : I) :
    val x (ddq a b i j) = chart.d a (chart.d b (metric x i j)) := by
  rw [← val_dq x r1 b i j]
  change half R * (chart.d a (chart.d b (raw x false i j)) +
      chart.d a (chart.d b (raw x false j i))) =
    chart.d a (half R * (chart.d b (raw x false i j) + chart.d b (raw x false j i)))
  rw [Derivation.leibniz, d_half, map_add, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

theorem val_movedD (a i j : I) : val x (movedD a i j) = chart.d a (metric x i j) :=
  val_dq x r1 a i j

theorem val_delta : val x deltaE = det (metric x) := by
  simp only [deltaE, minus, plus, prod, val_q, det]

theorem val_cof (i j : I) : val x (cofE i j) = cof (metric x) i j := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem contract (A B : Tensor E) :
    val x (pairE A B) = pair (fun i j => val x (A i j)) (fun i j => val x (B i j)) := by
  simp only [pairE, sum, prod, pair]

theorem val_kinetic : val x kinetic = kineticNum (metric x) (momentum x) := by
  simp only [kinetic, minus, prod, val_delta, contract, lit, val_p, val_q,
    loweredE, sum, kineticNum, pow_two]
  rfl

private theorem first_val (r : Radius) (l i j : I) :
    val x (firstE r l i j) = firstKind chart (metric x) l i j := by
  simp only [firstE, prod, lit, minus, plus, val_dq, firstKind]

private theorem firstD_val (a l i j : I) :
    val x (firstDE a l i j) = chart.d a (firstKind chart (metric x) l i j) := by
  simp only [firstDE, prod, lit, minus, plus, val_ddq, firstKind, Derivation.leibniz,
    d_half, map_add, map_sub, smul_eq_mul, mul_zero, add_zero]

private theorem gamma_val (r : Radius) (k i j : I) :
    val x (gammaE r k i j) = gamma chart (metric x) k i j := by
  simp only [gammaE, sum, prod, val_cof, first_val, gamma, levi]

private theorem gammaD_val (a k i j : I) :
    val x (gammaDE a k i j) = gammaD chart (metric x) a k i j := by
  simp only [gammaDE, sum, minus, prod, val_delta, val_cof, firstD_val, val_dq, gamma_val, gammaD]

theorem val_ricciE (i j : I) : val x (ricciE i j) = ricciNum chart (metric x) i j := by
  simp only [ricciE, sum, minus, plus, prod, gammaD_val, gamma_val, ricciNum]

theorem val_potential : val x potential = potentialNum chart (metric x) := by
  simp only [potential, minus, lit, contract, val_cof, val_ricciE, zero_sub, potentialNum]

theorem val_normal (f : R) :
    val x (normal f) = f * density chart (metric x) (momentum x) := by
  rw [normal, prod, lit, plus, val_kinetic, val_potential, density]

theorem val_shift (X : Vec R) :
    val x (shift X) = pair (momentum x) (lie chart X (metric x)) := by
  simp only [shift, contract, sum, prod, plus, lit, val_p, val_movedD, val_moved]
  rfl

theorem val_betaE (f g : R) (i : I) :
    val x (betaE f g i) = beta chart (metric x) f g i := by
  simp only [betaE, prod, sum, val_delta, val_cof, lit, beta, Pi.smul_apply,
    applyVec, Metric.wedge, Pi.sub_apply, grad, smul_eq_mul]
  ring

theorem val_betaShift (f g : R) :
    val x (betaShift f g) =
      pair (momentum x) (lie chart (beta chart (metric x) f g) (metric x)) := by
  simp only [betaShift, contract, sum, prod, plus, val_p, val_movedD, val_moved, diff, val_betaE]
  rfl

end Read

#print axioms project_at
#print axioms project_sym
#print axioms project_eq
#print axioms metric_sym
#print axioms momentum_sym
#print axioms val_q
#print axioms val_p
#print axioms val_moved
#print axioms val_dq
#print axioms val_ddq
#print axioms val_movedD
#print axioms val_delta
#print axioms val_cof
#print axioms val_kinetic
#print axioms val_ricciE
#print axioms val_potential
#print axioms val_normal
#print axioms val_shift
#print axioms val_betaE
#print axioms val_betaShift

end ADM.SplitADM
