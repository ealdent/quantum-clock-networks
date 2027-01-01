import BargmannNeutralSlice

/-! # Exact reduction of the full evolution

The only matrix input to the reduction is the entry selection rule.
Uniqueness of the full equation then gives the two-time identity.
-/
noncomputable section
namespace ADM.Quantum.Bargmann.Model
open Set ScaleQuantum
open scoped InnerProductSpace ComplexConjugate

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Model ι)

abbrev FullPhysical (n : ℕ) := (A.fullWindow n).Physical A.rate

def fullE (n : ℕ) (r : ℝ) : A.FullPhysical n ≃ₗᵢ[ℂ] State (FullBasis ι n) :=
  (A.fullWindow n).eval A.rate (mem_univ r)

def fullU (n : ℕ) (r s : ℝ) := (A.fullWindow n).U A.rate r s

theorem fullE_apply (n : ℕ) (r : ℝ) (ψ : A.FullPhysical n) :
    A.fullE n r ψ = ψ r := rfl

theorem full_evolve (n : ℕ) (r s : ℝ) (ψ : A.FullPhysical n) :
    A.fullU n r s (ψ s) = ψ r :=
  (A.fullWindow n).U_eval A.rate (mem_univ s) (mem_univ r) ψ

/-- A charged row has zero coupling to every neutral column. -/
theorem fullBlock_charged (n : ℕ) (r : ℝ) {p : FullBasis ι n}
    (hp : A.charge p.val ≠ 0) (q : A.Basis n) :
    A.fullBlock n r p (A.fullIndex n q) = 0 := by
  by_contra h
  exact hp ((A.sector r p.val q.val h).trans (A.basis_charge n q))

/-- The full matrix has no leakage out of the neutral sector. -/
theorem hamiltonian_zeroExtend (n : ℕ) (r : ℝ) (x : State (A.Basis n)) :
    hamiltonian (A.fullBlock n r) (A.zeroExtend n x) =
      A.zeroExtend n (hamiltonian (A.block n r) x) := by
  refine PiLp.ext fun p => ?_
  rw [hamiltonian_apply]
  have e : ∑ q : A.Basis n, A.fullBlock n r p (A.fullIndex n q) * x q =
      ∑ q, A.fullBlock n r p q * A.zeroExtend n x q := by
    refine Fintype.sum_of_injective (A.fullIndex n) (A.fullIndex n).injective _ _ ?_ ?_
    · intro q hq
      rw [A.zeroExtend_charged n x (mt (A.mem_range_fullIndex n q).mpr hq), mul_zero]
    · intro q
      rw [A.zeroExtend_fullIndex]
  rw [← e]
  by_cases hp : A.charge p.val = 0
  · obtain ⟨q, rfl⟩ := (A.mem_range_fullIndex n p).mpr hp
    rw [A.zeroExtend_fullIndex]
    rfl
  · rw [A.zeroExtend_charged n _ hp]
    exact Finset.sum_eq_zero fun q _ => by rw [A.fullBlock_charged n r hp q, zero_mul]

theorem generator_zeroExtend (n : ℕ) (r : ℝ) (x : State (A.Basis n)) :
    generator A.rate (A.fullBlock n r) (A.zeroExtend n x) =
      A.zeroExtend n (generator A.rate (A.block n r) x) := by
  rw [generator, generator, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    A.hamiltonian_zeroExtend, map_smul]

/-- The same entry rule gives commutation with *any* charge multiplier. -/
theorem hamiltonian_chargeMultiplier (n : ℕ) (r : ℝ) (b : (Fin 3 → ℝ) → ℂ)
    (x : State (FullBasis ι n)) :
    hamiltonian (A.fullBlock n r) (A.chargeMultiplier n b x) =
      A.chargeMultiplier n b (hamiltonian (A.fullBlock n r) x) := by
  refine PiLp.ext fun p => ?_
  rw [A.chargeMultiplier_apply, hamiltonian_apply, hamiltonian_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [A.chargeMultiplier_apply]
  by_cases h : A.fullBlock n r p q = 0
  · rw [h, zero_mul, zero_mul, mul_zero]
  · rw [A.sector r p.val q.val h, mul_left_comm]

theorem generator_chargeMultiplier (n : ℕ) (r : ℝ) (b : (Fin 3 → ℝ) → ℂ)
    (x : State (FullBasis ι n)) :
    generator A.rate (A.fullBlock n r) (A.chargeMultiplier n b x) =
      A.chargeMultiplier n b (generator A.rate (A.fullBlock n r) x) := by
  rw [generator, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    A.hamiltonian_chargeMultiplier, map_smul]

section Intertwining
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {H : ℝ → I → I → ℂ} {G : ℝ → J → J → ℂ} {κ : ℝ}

private theorem map_solves (L : State I →L[ℂ] State J)
    (comm : ∀ r x, generator κ (G r) (L x) = L (generator κ (H r) x))
    {ψ : ℝ → State I} (h : Solves κ H univ ψ) :
    Solves κ G univ (fun t => L (ψ t)) := by
  intro r hr
  rw [comm]
  exact (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r (h r hr)

private theorem map_U (W : Window H univ) (V : Window G univ)
    (L : State I →L[ℂ] State J)
    (comm : ∀ r x, generator κ (G r) (L x) = L (generator κ (H r) x))
    (r s : ℝ) (x : State I) :
    V.U κ r s (L x) = L (W.U κ r s x) := by
  have h := V.U_of_solves κ (map_solves L comm (W.solves κ (mem_univ s) x))
    (mem_univ s) (mem_univ r)
  rwa [W.U_self κ (mem_univ s)] at h

end Intertwining

theorem solves_zeroExtend (n : ℕ) {ψ : ℝ → State (A.Basis n)}
    (h : Solves A.rate (A.block n) univ ψ) :
    Solves A.rate (A.fullBlock n) univ (fun t => A.zeroExtend n (ψ t)) :=
  map_solves (A.zeroExtend n).toContinuousLinearMap (A.generator_zeroExtend n) h

theorem fullU_zeroExtend (n : ℕ) (r s : ℝ) (x : State (A.Basis n)) :
    A.fullU n r s (A.zeroExtend n x) = A.zeroExtend n (A.U n r s x) :=
  map_U (A.window n) (A.fullWindow n) (A.zeroExtend n).toContinuousLinearMap
    (A.generator_zeroExtend n) r s x

theorem fullU_chargeMultiplier (n : ℕ) (r s : ℝ) (b : (Fin 3 → ℝ) → ℂ)
    (x : State (FullBasis ι n)) :
    A.fullU n r s (A.chargeMultiplier n b x) = A.chargeMultiplier n b (A.fullU n r s x) :=
  map_U (A.fullWindow n) (A.fullWindow n) (A.chargeMultiplier n b)
    (fun t => A.generator_chargeMultiplier n t b) r s x

theorem fullU_chargeOp (n : ℕ) (r s : ℝ) (i : Fin 3) (x : State (FullBasis ι n)) :
    A.fullU n r s (A.chargeOp n i x) = A.chargeOp n i (A.fullU n r s x) :=
  A.fullU_chargeMultiplier n r s (fun c => c i) x

/-- The entry selection rule survives finite-time transport, for all charges. -/
theorem fullU_sector (n : ℕ) (r s : ℝ) (p q : FullBasis ι n)
    (h : A.fullU n r s (ket q) p ≠ 0) : A.charge p.val = A.charge q.val := by
  funext i
  have hk : A.chargeOp n i (ket q) = (A.charge q.val i : ℂ) • ket q := by
    refine PiLp.ext fun j => ?_
    rw [A.chargeOp_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
    by_cases hj : j = q
    · rw [hj]
    · rw [if_neg hj, mul_zero, mul_zero]
  have he := A.fullU_chargeOp n r s i (ket q)
  rw [hk, map_smul] at he
  have hp := congrArg (fun y : State (FullBasis ι n) => y p) he.symm
  change A.chargeOp n i (A.fullU n r s (ket q)) p =
    ((A.charge q.val i : ℂ) • A.fullU n r s (ket q)) p at hp
  rw [A.chargeOp_apply, PiLp.smul_apply, smul_eq_mul] at hp
  exact Complex.ofReal_injective (mul_right_cancel₀ h hp)

/-- The full propagator preserves the joint kernel in both time directions. -/
theorem fullU_mem_chargeKernel_iff (n : ℕ) (r s : ℝ) (x : State (FullBasis ι n)) :
    A.fullU n r s x ∈ A.chargeKernel n ↔ x ∈ A.chargeKernel n := by
  rw [A.mem_chargeKernel, A.mem_chargeKernel]
  exact forall_congr' fun i => by
    rw [← A.fullU_chargeOp, map_eq_zero_iff _ (A.fullU n r s).injective]

/-- Restriction of the full propagator, with inverse given by reverse transport. -/
def kernelU (n : ℕ) (r s : ℝ) : A.chargeKernel n ≃ₗᵢ[ℂ] A.chargeKernel n where
  toFun x := ⟨A.fullU n r s x.val, (A.fullU_mem_chargeKernel_iff n r s _).mpr x.property⟩
  invFun x := ⟨A.fullU n s r x.val, (A.fullU_mem_chargeKernel_iff n s r _).mpr x.property⟩
  left_inv x := Subtype.ext ((A.fullWindow n).U_inverse A.rate (mem_univ s) (mem_univ r) x.val)
  right_inv x := Subtype.ext ((A.fullWindow n).U_inverse A.rate (mem_univ r) (mem_univ s) x.val)
  map_add' x y := Subtype.ext (map_add (A.fullU n r s) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (A.fullU n r s) c x.val)
  norm_map' x := (A.fullU n r s).norm_map x.val

@[simp] theorem kernelU_apply (n : ℕ) (r s : ℝ) (x : A.chargeKernel n) :
    (A.kernelU n r s x).val = A.fullU n r s x.val := rfl

theorem kernelU_neutralSliceEquiv (n : ℕ) (r s : ℝ) (x : State (A.Basis n)) :
    A.kernelU n r s (A.neutralSliceEquiv n x) = A.neutralSliceEquiv n (A.U n r s x) :=
  Subtype.ext (A.fullU_zeroExtend n r s x)

#print axioms hamiltonian_zeroExtend
#print axioms generator_zeroExtend
#print axioms solves_zeroExtend
#print axioms fullU_zeroExtend
#print axioms fullU_chargeMultiplier
#print axioms fullU_sector
#print axioms fullU_mem_chargeKernel_iff
#print axioms kernelU_neutralSliceEquiv
end ADM.Quantum.Bargmann.Model
