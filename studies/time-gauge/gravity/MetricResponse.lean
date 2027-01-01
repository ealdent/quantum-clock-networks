import ClockOrbit

/-!
# The operator in the structure function

Evaluation at a chosen point is a linear test. Components of Q, and
multiplication by them, preserve the test space. A pair of first-harmonic
lapses isolates each column of Q. We test both the commutator of normal
constraints and the commutator with a component of Q.
-/
noncomputable section
open Electric FieldTest

namespace FieldTest
variable {X : Type} [AddCommGroup X] [Module ℝ X]

def multiplier (a : Expr X ℂ) : Module.End ℂ (Wave X) where
  toFun p := ⟨fun e => a.ev e * p.val e, by
    obtain ⟨b,hb⟩ := p.property
    exact ⟨.bil (LinearMap.mul ℝ ℂ) a b, by rw [← hb]; rfl⟩⟩
  map_add' p q := Subtype.ext (funext fun e => mul_add (a.ev e) (p.val e) (q.val e))
  map_smul' c p := Subtype.ext (funext fun e => mul_left_comm (a.ev e) c (p.val e))

@[simp] theorem mult_val (a : Expr X ℂ) (p : Wave X) (x : X) :
    (multiplier a p).val x = a.ev x * p.val x := rfl

theorem product_rule (a : Expr X ℂ) (P : Expr X X) (p : Wave X) (x : X) :
    (act P (multiplier a p)).val x =
      (P.along a).ev x * p.val x + a.ev x * (act P p).val x := by
  obtain ⟨b,hb⟩ := p.property
  rw [show p = test b from Subtype.ext hb.symm,
    show multiplier a (test b) = test (.bil (LinearMap.mul ℝ ℂ) a b) from rfl,
    act_test, act_test]
  rfl

theorem multiplier_comm (P : Expr X X) (a : Expr X ℂ) (p : Wave X) (x : X) :
    (momentum P (multiplier a p)).val x - (multiplier a (momentum P p)).val x =
      -Complex.I * (P.along a).ev x * p.val x := by
  simp only [mult_val, momentum, LinearMap.smul_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, product_rule]
  ring
end FieldTest

namespace TorusSpace
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000

theorem column (e : chart.Triad) (i j : Fin 3) :
    chart.shift (sn j) (cs j) e i = chart.metric e i j := by
  rw [chart.structure_function, Finset.sum_eq_single j]
  · have tr {S : Type} [CommRing S] (a b : S) (h : a ^ 2 + b ^ 2 = 1) :
        b * b - a * -a = 1 := by linear_combination h
    simp only [d_sn, d_cs, if_true]
    rw [tr _ _ (circle j), mul_one]
  · intro k _ hk
    simp [d_sn, d_cs, hk]
  · simp

def component (x : Point) (i : Fin 3) : chart.Flux →ₗ[ℝ] ℝ :=
  (eval x).toLinearMap.comp ((LinearMap.proj i).comp chart.solenoidal.subtype)

def squareAt (a : Expr chart.Triad chart.Flux) : Expr chart.Triad ℝ :=
  .bil (LinearMap.mul ℝ ℝ) (.lin (component 0 0) a) (.lin (component 0 0) a)

def Q : Expr chart.Triad ℂ := .lin Complex.ofRealCLM.toLinearMap
  (.add (.add (squareAt chart.x) (squareAt chart.y)) (squareAt chart.z))

theorem Q_val (e : chart.Triad) : Q.ev e = (eval 0 (chart.metric e 0 0) : ℂ) := by
  simp only [Electric.Chart.metric, map_add, map_mul]
  rfl

namespace Turning

theorem origin (a b : ℝ) : Q.ev (frame a b) = ((a^2 : ℝ) : ℂ) := by
  rw [Q_val]
  simp [Electric.Chart.metric, frame, U, V, Z, sq]

theorem change_Q (a b : ℝ) : ((chart.normal 1).along Q).ev (frame a b) = ((2*a*b : ℝ) : ℂ) := by
  let v := (chart.normal 1).ev (frame a b)
  have hf (s : ℝ) : frame a b + s • v = frame (a + s*b) (b + s*a) := by
    simp only [v, motion, Prod.smul_mk, frame, Prod.mk_add_mk, add_smul,
      mul_smul, smul_zero, add_zero]
  have h := (Expr.line (chart.normal 1) Q (frame a b)).derivative
  change HasDerivAt (fun s => Q.ev (frame a b + s • v)) _ 0 at h
  simp_rw [hf, origin] at h
  have h' := (((hasDerivAt_id (0:ℝ)).mul_const b).const_add a).pow 2
  apply h.unique
  simpa [mul_assoc, mul_comm, mul_left_comm] using h'.ofReal_comp

theorem noncentral (p : Wave chart.Triad) (a b : ℝ) :
    (momentum (chart.normal 1) (multiplier Q p)).val (frame a b)
      - (multiplier Q (momentum (chart.normal 1) p)).val (frame a b) =
      -Complex.I * ((2*a*b : ℝ) : ℂ) * p.val (frame a b) := by
  rw [multiplier_comm, change_Q]

theorem vertical (a b : ℝ) : chart.shift (sn 2) (cs 2) (frame a b) = Z := by
  funext i
  rw [column]
  fin_cases i <;> simp [Electric.Chart.metric, frame, U, V, Z]

def witness : Wave chart.Triad :=
  test (.lin Complex.ofRealCLM.toLinearMap (.lin (component 0 1) chart.x))

theorem z_response (a b : ℝ) :
    (act (chart.spatial Z) witness).val (frame a b) = (a : ℂ) := by
  have dz : chart.move Z A = B := by
    rw [← DA, chart.twist_eq, D_val, one_smul]
  rw [witness, act_test]
  change (component 0 1 ((chart.spatial Z).ev (frame a b)).1 : ℂ) = _
  rw [chart.spatial_ev]
  change (component 0 1 (chart.move Z (a • A)) : ℂ) = _
  rw [map_smul, dz, map_smul, smul_eq_mul]
  have h : component 0 1 B = 1 := by
    change eval 0 (B.val 1) = 1
    simp [V]
  rw [h, mul_one]

theorem normal_comm (a b : ℝ) :
    (momentum (chart.normal (sn 2)) (momentum (chart.normal (cs 2)) witness)).val (frame a b)
    - (momentum (chart.normal (cs 2)) (momentum (chart.normal (sn 2)) witness)).val (frame a b) =
    (a : ℂ) := by
  rw [(chart.algebra Z Z (sn 2) (cs 2) (frame a b) witness).2.2, vertical]
  change Complex.I * (-Complex.I * (act (chart.spatial Z) witness).val (frame a b)) = _
  rw [z_response, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

#print axioms column
#print axioms noncentral
#print axioms normal_comm
end Turning
end TorusSpace
