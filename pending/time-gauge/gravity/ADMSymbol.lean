import ADMBridge
import ADMMixed

/-!
# Pairings, shift vector fields and their adjoints

The type of the two entries is common to both sides of the pairing.
As a momentum p=(P,ρ) it means a contravariant symmetric tensor density
and a scalar density. As a tangent h=(δq,δφ) it means a covariant
symmetric tensor and a scalar. No volume factor enters this pairing.
-/
noncomputable section
namespace ADM.Symbol

abbrev Field (R : Type) := Tensor R × R
variable {R : Type} [CommRing R]

def contract (p h : Field R) := pair p.1 h.1 + p.2 * h.2

theorem contract_swap (p h : Field R) : contract p h = contract h p := by
  rw [contract, contract, pair_comm, mul_comm]

theorem contract_add (p h k : Field R) :
    contract p (h + k) = contract p h + contract p k := by
  simp only [contract, Prod.fst_add, Prod.snd_add, pair_add, mul_add]
  abel

theorem contract_mul (p h : Field R) (r : R) :
    contract p (r • h) = r * contract p h := by
  simp only [contract, Prod.smul_fst, Prod.smul_snd, pair_mul, smul_eq_mul]
  ring

variable [Algebra ℝ R] {C : Chart R} (g : Metric C) (L : Integral C)

def test (p h : Field R) : ℝ := L.avg (contract p h)

theorem test_swap (p h : Field R) : test L p h = test L h p := by
  rw [test, contract_swap]
  rfl

theorem test_add (p h k : Field R) : test L p (h+k) = test L p h + test L p k := by
  rw [test, contract_add, map_add]
  rfl

theorem test_sub (p h k : Field R) : test L p (h-k) = test L p h - test L p k := by
  rw [eq_sub_iff_add_eq, ← test_add, sub_add_cancel]

theorem real_scale (h : Field R) (r : ℝ) : r • h = constR R r • h := by
  apply Prod.ext
  · ext i j
    exact Algebra.smul_def _ _
  · exact Algebra.smul_def _ _

theorem test_smul (p h : Field R) (r : ℝ) : test L p (r • h) = r * test L p h := by
  rw [real_scale, test, contract_mul, average_const]
  rfl

def pairing : Field R →ₗ[ℝ] Field R →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (test L)
    (fun a b h => by rw [test_swap, test_add, test_swap L h a, test_swap L h b])
    (fun r a h => by rw [test_swap, test_smul, test_swap, smul_eq_mul])
    (test_add L)
    (fun r a h => test_smul L a h r)

/-- Field-space vector supplied by a fixed shift. -/
def v (φ : R) (X : Vec R) : Field R := (lie C X g.q, C.dir X φ)

/-- Its field derivative, with q and φ varied and X held fixed. -/
def dv (C : Chart R) (X : Vec R) (h : Field R) : Field R := (lie C X h.1, C.dir X h.2)

def rate (C : Chart R) (X : Vec R) (p : Field R) : Field R :=
  (momentumRate C X p.1, densityRate C X p.2)

def adjoint (C : Chart R) (X : Vec R) (p : Field R) : Field R := -rate C X p

theorem dv_add (X : Vec R) (h k : Field R) :
    dv C X (h+k) = dv C X h + dv C X k := by
  apply Prod.ext
  · simp only [dv, Prod.fst_add, lie_eq, flow_add, act_add, add_act]
    abel
  · exact C.dir_add _ _ _

theorem dv_smul (X : Vec R) (h : Field R) (r : ℝ) :
    dv C X (r • h) = r • dv C X h := by
  apply Prod.ext
  · ext i j
    simp only [dv, Prod.smul_fst, lie, Pi.smul_apply, Derivation.map_smul, mul_smul_comm,
      smul_mul_assoc, ← smul_add, Finset.smul_sum]
  · simp only [dv, Prod.smul_snd, Electric.Chart.dir, Derivation.map_smul,
      mul_smul_comm, Finset.smul_sum]

def shiftLinear (C : Chart R) (X : Vec R) : Field R →ₗ[ℝ] Field R where
  toFun := dv C X
  map_add' := dv_add X
  map_smul' r h := dv_smul X h r

theorem dv_exact (φ : R) (X : Vec R) (h : Field R) (r : ℝ) :
    (lie C X (g.q + r • h.1), C.dir X (φ + r • h.2)) = v g φ X + r • dv C X h := by
  change dv C X ((g.q,φ) + r • h) = _
  rw [dv_add, dv_smul]
  rfl

/-- The orientation is d v_X[v_Y] minus d v_Y[v_X]. -/
theorem shift_commutator (φ : R) (X Y : Vec R) :
    dv C X (v g φ Y) - dv C Y (v g φ X) = v g φ (C.br X Y) :=
  Prod.ext (lie_br C X Y g.q) (C.br_dir X Y φ).symm

theorem rate_sym (X : Vec R) (p : Field R) (hp : Sym p.1) :
    Sym (rate C X p).1 := by
  intro i j
  simp only [rate, momentumRate, Pi.add_apply, Pi.smul_apply, up_sym C X _ hp i j, hp i j]

/-- The momentum rate is the negative adjoint of the tangent action.
The proof uses only Stokes on the closed slice. -/
theorem rate_test (X : Vec R) (p h : Field R) :
    test L (rate C X p) h + test L p (dv C X h) = 0 := by
  have ht := each_density C X L (pair p.1 h.1)
  rw [← momentum_lie] at ht
  have hs := smear_density C X L p.2 h.2
  rw [mul_comm h.2, mul_comm _ p.2] at hs
  simp only [test, contract, rate, dv, map_add] at ht hs ⊢
  linarith

theorem adjoint_test (X : Vec R) (p h : Field R) :
    test L p (dv C X h) = test L (adjoint C X p) h := by
  have hh := rate_test L X p h
  rw [adjoint, test_swap L (-_)]
  have hneg (q : Field R) : test L h (-q) = -test L h q := by
    change pairing L h (-q) = -pairing L h q
    rw [map_neg]
  rw [hneg, test_swap L h]
  linarith

theorem adjoint_sym (X : Vec R) (p : Field R) (hp : Sym p.1) :
    Sym (adjoint C X p).1 := fun i j => congrArg Neg.neg (rate_sym (C := C) X p hp i j)

theorem adjoint_add (X : Vec R) (p q : Field R) :
    adjoint C X (p+q) = adjoint C X p + adjoint C X q := by
  apply Prod.ext
  · simp only [adjoint, rate, momentumRate, up, Prod.fst_neg, Prod.fst_add, flow_add,
      act_add, add_act, smul_add]
    abel
  · simp only [adjoint, rate, densityRate, Prod.snd_neg, Prod.snd_add, Electric.Chart.dir_add,
      mul_add]
    abel

theorem adjoint_smul (X : Vec R) (p : Field R) (r : ℝ) :
    adjoint C X (r • p) = r • adjoint C X p := by
  have e (a : R) : C.dir X (r • a) = r • C.dir X a := by
    simp only [Electric.Chart.dir, Derivation.map_smul, mul_smul_comm, Finset.smul_sum]
  apply Prod.ext
  · ext i j
    simp only [adjoint, rate, momentumRate, up, Prod.smul_fst, Prod.fst_neg, Pi.add_apply,
      Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, flow, e, act, transpose, smul_eq_mul,
      smul_neg, smul_add, smul_sub, Finset.smul_sum, mul_smul_comm, smul_mul_assoc]
  · simp only [adjoint, rate, densityRate, Prod.smul_snd, Prod.snd_neg, e, mul_smul_comm,
      smul_neg, smul_add]

def adjointLinear (C : Chart R) (X : Vec R) : Field R →ₗ[ℝ] Field R where
  toFun := adjoint C X
  map_add' := adjoint_add X
  map_smul' r p := adjoint_smul X p r

#print axioms pairing
#print axioms adjointLinear
#print axioms dv_exact
#print axioms shift_commutator
#print axioms adjoint_test

end ADM.Symbol
