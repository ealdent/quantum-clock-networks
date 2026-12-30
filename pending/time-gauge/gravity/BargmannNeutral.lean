import BargmannNeutralGauge

/-! # The simultaneous physical kernel in the full cutoff

`FullPhysical` already imposes the differential constraint. On that
Hilbert space, `physicalKernel` imposes all three residual charges.
`neutralPhysicalEquiv` is the unitary onto this joint kernel. The
criterion `simultaneous_iff` starts instead with an arbitrary history.
-/
noncomputable section
namespace ADM.Quantum.Bargmann.Model
open Set ScaleQuantum
open scoped InnerProductSpace ComplexConjugate

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Model ι)

/-- Pointwise zero extension of the entire solution. -/
def extendPhysical (n : ℕ) : A.Physical n →ₗᵢ[ℂ] A.FullPhysical n where
  toFun ψ := ((A.fullWindow n).asKernel A.rate).symm
    ⟨⟨fun t => A.zeroExtend n (ψ t),
      fun t ht => (A.solves_zeroExtend n ψ.solves t ht).differentiableAt,
      fun t ht => (ht (mem_univ t)).elim⟩, mem_kernel_iff.mpr (A.solves_zeroExtend n ψ.solves)⟩
  map_add' ψ φ := Window.Physical.ext_iff.mpr fun t _ => map_add (A.zeroExtend n) (ψ t) (φ t)
  map_smul' c ψ := Window.Physical.ext_iff.mpr fun t _ => map_smul (A.zeroExtend n) c (ψ t)
  norm_map' ψ := by
    rw [← (A.fullE n 0).norm_map, ← (A.E n 0).norm_map]
    exact (A.zeroExtend n).norm_map (ψ 0)

@[simp] theorem extendPhysical_apply (n : ℕ) (ψ : A.Physical n) (r : ℝ) :
    A.extendPhysical n ψ r = A.zeroExtend n (ψ r) := rfl

/-- Transport each charge to solutions. The evaluation formula below holds
at every time, independently of the reference time used in this definition. -/
def physicalCharge (n : ℕ) (i : Fin 3) : A.FullPhysical n →L[ℂ] A.FullPhysical n :=
  (A.fullE n 0).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((A.chargeOp n i).comp (A.fullE n 0).toLinearIsometry.toContinuousLinearMap)

theorem physicalCharge_apply (n : ℕ) (i : Fin 3) (ψ : A.FullPhysical n) (r : ℝ) :
    A.physicalCharge n i ψ r = A.chargeOp n i (ψ r) := by
  have h₀ : A.physicalCharge n i ψ 0 = A.chargeOp n i (ψ 0) :=
    (A.fullE n 0).apply_symm_apply (A.chargeOp n i (ψ 0))
  rw [← A.full_evolve n r 0 (A.physicalCharge n i ψ), h₀, A.fullU_chargeOp, A.full_evolve]

theorem physicalCharge_symmetric (n : ℕ) (i : Fin 3) (ψ φ : A.FullPhysical n) :
    ⟪ψ, A.physicalCharge n i φ⟫_ℂ = ⟪A.physicalCharge n i ψ, φ⟫_ℂ := by
  rw [← (A.fullE n 0).inner_map_map, ← (A.fullE n 0).inner_map_map (A.physicalCharge n i ψ) φ]
  simp only [fullE_apply, physicalCharge_apply, chargeOp_symmetric]

theorem physicalCharge_commute (n : ℕ) (i j : Fin 3) (ψ : A.FullPhysical n) :
    A.physicalCharge n i (A.physicalCharge n j ψ) =
      A.physicalCharge n j (A.physicalCharge n i ψ) := by
  refine Window.Physical.ext_iff.mpr fun t _ => ?_
  simp only [physicalCharge_apply]
  exact A.chargeOp_commute n i j (ψ t)

/-- Three simultaneous kernels inside the full differential kernel, with
the inherited physical inner product. -/
def physicalKernel (n : ℕ) : Submodule ℂ (A.FullPhysical n) :=
  ⨅ i : Fin 3, LinearMap.ker (A.physicalCharge n i).toLinearMap

/-- Any one prescribed time suffices to test all three constraints. -/
theorem mem_physicalKernel (n : ℕ) (s : ℝ) (ψ : A.FullPhysical n) :
    ψ ∈ A.physicalKernel n ↔ ∀ i, A.chargeOp n i (ψ s) = 0 := by
  simp only [physicalKernel, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine forall_congr' fun i => ?_
  rw [← (A.fullE n s).injective.eq_iff, map_zero, A.fullE_apply, A.physicalCharge_apply]

theorem physicalKernel_at (n : ℕ) (s : ℝ) (ψ : A.FullPhysical n) :
    ψ ∈ A.physicalKernel n ↔ ψ s ∈ A.chargeKernel n :=
  (A.mem_physicalKernel n s ψ).trans (A.mem_chargeKernel n (ψ s)).symm

theorem physicalKernel_all (n : ℕ) (ψ : A.FullPhysical n) :
    ψ ∈ A.physicalKernel n ↔ ∀ t i, A.chargeOp n i (ψ t) = 0 :=
  ⟨fun h t => (A.mem_physicalKernel n t ψ).mp h, fun h => (A.mem_physicalKernel n 0 ψ).mpr (h 0)⟩

theorem physicalKernel_fixed_at (n : ℕ) (s : ℝ) (ψ : A.FullPhysical n) :
    ψ ∈ A.physicalKernel n ↔ ∀ u, A.gauge n u (ψ s) = ψ s :=
  (A.physicalKernel_at n s ψ).trans (A.chargeKernel_iff_fixed n (ψ s))

/-- The simultaneous kernel is precisely the fixed space of the ℝ³ action
on solutions. -/
theorem physicalKernel_fixed (n : ℕ) (ψ : A.FullPhysical n) :
    ψ ∈ A.physicalKernel n ↔ ∀ u, A.physicalGauge n u ψ = ψ := by
  rw [A.physicalKernel_fixed_at n 0]
  refine forall_congr' fun u => ?_
  rw [← (A.fullE n 0).injective.eq_iff]
  simp only [fullE_apply, physicalGauge_apply]

/-- No other full solutions satisfy the simultaneous constraints. -/
theorem range_extendPhysical (n : ℕ) :
    LinearMap.range (A.extendPhysical n).toLinearMap = A.physicalKernel n := by
  refine Submodule.ext fun ψ => ?_
  rw [A.physicalKernel_at n 0, ← A.range_zeroExtend]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ 0, rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨(A.E n 0).symm x, (A.fullE n 0).injective ?_⟩
    change A.zeroExtend n ((A.E n 0) ((A.E n 0).symm x)) = ψ 0
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hx

/-- Unitary equivalence of the neutral dynamics and the simultaneous kernel. -/
def neutralPhysicalEquiv (n : ℕ) : A.Physical n ≃ₗᵢ[ℂ] A.physicalKernel n :=
  (A.extendPhysical n).equivRange.trans (LinearIsometryEquiv.ofEq _ _ (A.range_extendPhysical n))

@[simp] theorem neutralPhysicalEquiv_apply (n : ℕ) (ψ : A.Physical n) (r : ℝ) :
    (A.neutralPhysicalEquiv n ψ).val r = A.zeroExtend n (ψ r) := rfl

/-- Evaluation is unitary between the two simultaneous kernels. -/
def kernelEval (n : ℕ) (s : ℝ) : A.physicalKernel n ≃ₗᵢ[ℂ] A.chargeKernel n :=
  (A.neutralPhysicalEquiv n).symm.trans ((A.E n s).trans (A.neutralSliceEquiv n))

theorem kernelEval_neutralPhysicalEquiv (n : ℕ) (s : ℝ) (ψ : A.Physical n) :
    A.kernelEval n s (A.neutralPhysicalEquiv n ψ) = A.neutralSliceEquiv n (A.E n s ψ) := by
  rw [kernelEval, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  rfl

@[simp] theorem kernelEval_apply (n : ℕ) (s : ℝ) (ψ : A.physicalKernel n) :
    (A.kernelEval n s ψ).val = ψ.val s := by
  obtain ⟨φ, rfl⟩ := (A.neutralPhysicalEquiv n).surjective ψ
  rw [A.kernelEval_neutralPhysicalEquiv]
  rfl

theorem kernelU_kernelEval (n : ℕ) (r s : ℝ) (ψ : A.physicalKernel n) :
    A.kernelU n r s (A.kernelEval n s ψ) = A.kernelEval n r ψ := by
  apply Subtype.ext
  rw [A.kernelU_apply, A.kernelEval_apply, A.kernelEval_apply, A.full_evolve]

/-- On the original domain of the full differential constraint, its
vanishing and the three charge tests at one time are necessary and
sufficient for a unique neutral physical history, at *every* time. -/
theorem simultaneous_iff (n : ℕ) (s : ℝ) (f : histories (FullBasis ι n) univ) :
    (constraint A.rate (A.fullBlock n) univ f = 0 ∧ ∀ i, A.chargeOp n i (f.val s) = 0) ↔
      ∃! φ : A.Physical n, ∀ t, A.zeroExtend n (φ t) = f.val t := by
  constructor
  · rintro ⟨hf, hq⟩
    let ψ : A.FullPhysical n := ((A.fullWindow n).asKernel A.rate).symm
      ⟨f, LinearMap.mem_ker.mpr hf⟩
    have hm : ψ ∈ A.physicalKernel n := (A.mem_physicalKernel n s ψ).mpr hq
    rw [← A.range_extendPhysical] at hm
    obtain ⟨φ, hφ⟩ := hm
    change A.extendPhysical n φ = ψ at hφ
    refine ⟨φ, ?_, ?_⟩
    · intro t
      rw [← A.extendPhysical_apply, hφ]
      rfl
    · intro χ hχ
      apply (A.extendPhysical n).injective
      rw [hφ]
      exact Window.Physical.ext_iff.mpr fun t _ => hχ t
  · rintro ⟨φ, hφ, _⟩
    constructor
    · apply LinearMap.mem_ker.mp
      apply mem_kernel_iff.mpr
      exact (A.solves_zeroExtend n φ.solves).congr isOpen_univ fun t _ => (hφ t).symm
    · rw [← A.mem_chargeKernel, ← A.range_zeroExtend]
      exact ⟨φ s, hφ s⟩

#print axioms extendPhysical
#print axioms physicalCharge_apply
#print axioms physicalCharge_symmetric
#print axioms physicalCharge_commute
#print axioms mem_physicalKernel
#print axioms physicalKernel_all
#print axioms physicalKernel_fixed_at
#print axioms physicalKernel_fixed
#print axioms range_extendPhysical
#print axioms neutralPhysicalEquiv
#print axioms kernelEval_neutralPhysicalEquiv
#print axioms kernelEval_apply
#print axioms kernelU_kernelEval
#print axioms simultaneous_iff
end ADM.Quantum.Bargmann.Model
