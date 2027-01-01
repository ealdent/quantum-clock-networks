import BargmannModel

/-! # The three diagonal constraints at a fixed occupation cutoff

The full cutoff retains all charges. The neutral inclusion is an isometry
onto the intersection of the kernels of the three real charge multipliers.
-/
noncomputable section
namespace ADM.Quantum.Bargmann.Model
open Set ScaleQuantum
open scoped InnerProductSpace ComplexConjugate

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Model ι)

/-- All occupation columns of degree at most `n`, independent of the charges. -/
abbrev FullBasis (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) := ↥(cutoff ι n)

def fullBlock (n : ℕ) (r : ℝ) (p q : FullBasis ι n) := A.H r p.val q.val

theorem fullWindow (n : ℕ) : Window (A.fullBlock n) univ :=
  ⟨isOpen_univ, convex_univ,
    fun p q => (A.smooth p.val q.val).continuous.continuousOn,
    fun r _ p q => A.symmetric r p.val q.val⟩

def fullIndex (n : ℕ) : A.Basis n ↪ FullBasis ι n where
  toFun p := ⟨p.val, (mem_cutoff _ _).mpr ((A.mem_support n _).mp p.property).1⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun p : FullBasis ι n => p.val) h)

@[simp] theorem fullIndex_val (n : ℕ) (q : A.Basis n) :
    (A.fullIndex n q).val = q.val := rfl

@[simp] theorem basis_charge (n : ℕ) (q : A.Basis n) :
    A.charge q.val = 0 := ((A.mem_support n _).mp q.property).2

theorem mem_range_fullIndex (n : ℕ) (p : FullBasis ι n) :
    p ∈ range (A.fullIndex n) ↔ A.charge p.val = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    exact A.basis_charge n q
  · intro h
    exact ⟨⟨p.val, (A.mem_support n _).mpr ⟨(mem_cutoff _ _).mp p.property, h⟩⟩, rfl⟩

private def extendAlong {I J : Type} [Fintype I] [Fintype J] (e : I ↪ J) :
    State I →ₗᵢ[ℂ] State J where
  toFun x := WithLp.toLp 2 (Function.extend e x 0)
  map_add' x y := by
    refine PiLp.ext fun p => ?_
    change Function.extend e (x + y : State I) 0 p =
      Function.extend e x 0 p + Function.extend e y 0 p
    by_cases hp : p ∈ range e
    · obtain ⟨q, rfl⟩ := hp
      simp only [e.injective.extend_apply, PiLp.add_apply]
    · simp only [Function.extend_apply' _ _ _ hp, Pi.zero_apply, zero_add]
  map_smul' c x := by
    refine PiLp.ext fun p => ?_
    change Function.extend e (c • x : State I) 0 p = c • Function.extend e x 0 p
    by_cases hp : p ∈ range e
    · obtain ⟨q, rfl⟩ := hp
      simp only [e.injective.extend_apply, PiLp.smul_apply]
    · simp only [Function.extend_apply' _ _ _ hp, Pi.zero_apply, smul_zero]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply congrArg Real.sqrt
    symm
    refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro p hp
      change ‖Function.extend e x 0 p‖ ^ 2 = 0
      simp [Function.extend_apply' _ _ _ hp]
    · intro q
      change ‖x q‖ ^ 2 = ‖Function.extend e x 0 (e q)‖ ^ 2
      rw [e.injective.extend_apply]

/-- Preserve neutral amplitudes and put zero in every charged column. -/
def zeroExtend (n : ℕ) : State (A.Basis n) →ₗᵢ[ℂ] State (FullBasis ι n) :=
  extendAlong (A.fullIndex n)

@[simp] theorem zeroExtend_fullIndex (n : ℕ) (x : State (A.Basis n)) (q : A.Basis n) :
    A.zeroExtend n x (A.fullIndex n q) = x q :=
  (A.fullIndex n).injective.extend_apply x 0 q

theorem zeroExtend_charged (n : ℕ) (x : State (A.Basis n)) {p : FullBasis ι n}
    (hp : A.charge p.val ≠ 0) : A.zeroExtend n x p = 0 :=
  Function.extend_apply' (f := A.fullIndex n) x (0 : FullBasis ι n → ℂ) p
    (mt (A.mem_range_fullIndex n p).mp hp)

theorem mem_range_zeroExtend (n : ℕ) (x : State (FullBasis ι n)) :
    x ∈ LinearMap.range (A.zeroExtend n).toLinearMap ↔
      ∀ p, A.charge p.val ≠ 0 → x p = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ p hp
    exact A.zeroExtend_charged n y hp
  · intro h
    let y : State (A.Basis n) := WithLp.toLp 2 fun q => x (A.fullIndex n q)
    refine ⟨y, PiLp.ext fun p => ?_⟩
    change A.zeroExtend n y p = x p
    by_cases hp : A.charge p.val = 0
    · obtain ⟨q, rfl⟩ := (A.mem_range_fullIndex n p).mpr hp
      exact A.zeroExtend_fullIndex n y q
    · rw [A.zeroExtend_charged n y hp, h p hp]

/-- A diagonal operator constant on each charge sector. -/
def chargeMultiplier (n : ℕ) (b : (Fin 3 → ℝ) → ℂ) :
    State (FullBasis ι n) →L[ℂ] State (FullBasis ι n) :=
  hamiltonian (fun p q => if p = q then b (A.charge p.val) else 0)

@[simp] theorem chargeMultiplier_apply (n : ℕ) (b : (Fin 3 → ℝ) → ℂ)
    (x : State (FullBasis ι n)) (p : FullBasis ι n) :
    A.chargeMultiplier n b x p = b (A.charge p.val) * x p := by
  simp [chargeMultiplier, hamiltonian_apply]

/-- The three diagonal charge operators in the full occupation basis. -/
def chargeOp (n : ℕ) (i : Fin 3) : State (FullBasis ι n) →L[ℂ] State (FullBasis ι n) :=
  A.chargeMultiplier n fun c => c i

@[simp] theorem chargeOp_apply (n : ℕ) (i : Fin 3) (x : State (FullBasis ι n))
    (p : FullBasis ι n) : A.chargeOp n i x p = (A.charge p.val i : ℂ) * x p :=
  A.chargeMultiplier_apply n _ x p

theorem chargeOp_symmetric (n : ℕ) (i : Fin 3) (x y : State (FullBasis ι n)) :
    ⟪x, A.chargeOp n i y⟫_ℂ = ⟪A.chargeOp n i x, y⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, chargeOp_apply, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem chargeOp_commute (n : ℕ) (i j : Fin 3) (x : State (FullBasis ι n)) :
    A.chargeOp n i (A.chargeOp n j x) = A.chargeOp n j (A.chargeOp n i x) := by
  refine PiLp.ext fun p => ?_
  simp only [chargeOp_apply]
  exact mul_left_comm _ _ _

def chargeKernel (n : ℕ) : Submodule ℂ (State (FullBasis ι n)) :=
  ⨅ i : Fin 3, LinearMap.ker (A.chargeOp n i).toLinearMap

theorem mem_chargeKernel (n : ℕ) (x : State (FullBasis ι n)) :
    x ∈ A.chargeKernel n ↔ ∀ i, A.chargeOp n i x = 0 := by
  simp only [chargeKernel, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

theorem chargeKernel_iff (n : ℕ) (x : State (FullBasis ι n)) :
    x ∈ A.chargeKernel n ↔ ∀ p, A.charge p.val ≠ 0 → x p = 0 := by
  rw [A.mem_chargeKernel]
  constructor
  · intro h p hp
    by_contra hx
    apply hp
    funext i
    have hi := congrArg (fun y : State (FullBasis ι n) => y p) (h i)
    change A.chargeOp n i x p = 0 at hi
    rw [A.chargeOp_apply] at hi
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right hx)
  · intro h i
    refine PiLp.ext fun p => ?_
    rw [A.chargeOp_apply, PiLp.zero_apply]
    by_cases hp : A.charge p.val = 0
    · simp [hp]
    · rw [h p hp, mul_zero]

theorem range_zeroExtend (n : ℕ) :
    LinearMap.range (A.zeroExtend n).toLinearMap = A.chargeKernel n := by
  exact Submodule.ext fun x => (A.mem_range_zeroExtend n x).trans (A.chargeKernel_iff n x).symm

/-- The unitary identification on a time slice, with the inherited full-cutoff norm. -/
def neutralSliceEquiv (n : ℕ) : State (A.Basis n) ≃ₗᵢ[ℂ] A.chargeKernel n :=
  (A.zeroExtend n).equivRange.trans (LinearIsometryEquiv.ofEq _ _ (A.range_zeroExtend n))

@[simp] theorem neutralSliceEquiv_apply (n : ℕ) (x : State (A.Basis n)) :
    (A.neutralSliceEquiv n x).val = A.zeroExtend n x := rfl

#print axioms fullWindow
#print axioms zeroExtend
#print axioms mem_range_zeroExtend
#print axioms chargeOp_symmetric
#print axioms chargeOp_commute
#print axioms range_zeroExtend
#print axioms neutralSliceEquiv
end ADM.Quantum.Bargmann.Model
