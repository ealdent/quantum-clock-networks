import TorusFluctUnitEven

/-! # The shear units and their imaginary readout preserve the physical sector -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open AntiWick.Infinite (neutral momentum mem_neutral component)

theorem seat_shear_momentum (j : Fin 5) (n : ℕ) (r : Rest (.inl j)) :
    momentum (seat (.inl j) n r) = momentum r.val := by
  funext l
  simp only [momentum,seat,Multiset.map_add,Multiset.map_replicate,Multiset.sum_add,
    Multiset.sum_replicate]
  rw [show AntiWick.Infinite.component l (.inl j) = 0 from rfl,smul_zero,zero_add]

theorem E_preserves_neutral (j : Fin 5) (n m : ℕ) {x : Space} (hx : x ∈ neutral) :
    E (.inl j) n m x ∈ neutral := by
  intro μ hμ
  obtain ⟨k,r,rfl⟩ := seats_cover (.inl j) μ
  rw [E_coord]
  split
  · apply (mem_neutral x).mp hx
    rwa [seat_shear_momentum] at hμ ⊢
  · rfl

def shearMatrixUnit (j : Fin 5) (n m : ℕ) : ↥neutral →L[ℂ] ↥neutral :=
  ((E (.inl j) n m).comp neutral.subtypeL).codRestrict neutral
    (fun x => E_preserves_neutral j n m x.property)

theorem shearMatrixUnit_apply (j : Fin 5) (n m : ℕ) (x : ↥neutral) :
    (shearMatrixUnit j n m x).val = E (.inl j) n m x.val := rfl

theorem shearMatrixUnit_adjoint (j : Fin 5) (n m : ℕ) :
    (shearMatrixUnit j n m).adjoint = shearMatrixUnit j m n := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪E (.inl j) n m x.val,y.val⟫_ℂ = ⟪x.val,E (.inl j) m n y.val⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right,E_adjoint]

theorem shearMatrixUnit_norm (j : Fin 5) (n m : ℕ) : ‖shearMatrixUnit j n m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  exact (E (.inl j) n m).le_of_opNorm_le (E_norm _ _ _) x.val

theorem shearMatrixUnit_mul (j : Fin 5) (n m k l : ℕ) :
    shearMatrixUnit j n m * shearMatrixUnit j k l = if m = k then shearMatrixUnit j n l else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  rw [ContinuousLinearMap.mul_apply,shearMatrixUnit_apply,shearMatrixUnit_apply,
    ← ContinuousLinearMap.mul_apply,E_mul]
  split <;> rfl

/-- The imaginary first off-diagonal entry as one fixed physical observable. -/
def shearReadout (j : Fin 5) : ↥neutral →L[ℂ] ↥neutral :=
  (-Complex.I / 2) • (shearMatrixUnit j 0 2 - shearMatrixUnit j 2 0)

theorem shearReadout_selfAdjoint (j : Fin 5) : IsSelfAdjoint (shearReadout j) := by
  change (shearReadout j).adjoint = shearReadout j
  rw [shearReadout,map_smulₛₗ,map_sub,shearMatrixUnit_adjoint,shearMatrixUnit_adjoint]
  simp only [map_div₀,map_neg,Complex.conj_I,map_ofNat,neg_neg,neg_div,smul_sub,neg_smul]
  abel

theorem shearReadout_expect (j : Fin 5) (x : ↥neutral) :
    expect (shearReadout j) x = (unitEntry (.inl j) x.val 0 1).im := by
  rw [expect,shearReadout,ContinuousLinearMap.smul_apply,inner_smul_right,
    ContinuousLinearMap.sub_apply,inner_sub_right]
  change ((-Complex.I / 2) *
    (unitEntry (.inl j) x.val 0 1 - unitEntry (.inl j) x.val 1 0)).re = _
  have e (z : ℂ) : ((-Complex.I / 2) * (z - conj z)).re = z.im := by
    simp
    ring
  rw [← unitEntry_conj (.inl j) x.val 0 1,e]

private theorem shear_pair_norm (j : Fin 5) : ‖shearMatrixUnit j 0 2 - shearMatrixUnit j 2 0‖ = 1 := by
  let A := shearMatrixUnit j 0 2 - shearMatrixUnit j 2 0
  let P := shearMatrixUnit j 0 0 + shearMatrixUnit j 2 2
  have ha : A.adjoint * A = P := by
    dsimp only [A,P]
    rw [map_sub,shearMatrixUnit_adjoint,shearMatrixUnit_adjoint,sub_mul,mul_sub,mul_sub]
    norm_num [shearMatrixUnit_mul]
    abel
  have hp : P.adjoint * P = P := by
    dsimp only [P]
    rw [map_add,shearMatrixUnit_adjoint,shearMatrixUnit_adjoint,add_mul,mul_add,mul_add]
    norm_num [shearMatrixUnit_mul]
  have hv : ⟪vacuum,P vacuum⟫_ℂ = 1 := by
    dsimp only [P]
    rw [ContinuousLinearMap.add_apply,inner_add_right]
    change ⟪vacuum.val,E (.inl j) 0 0 vacuum.val⟫_ℂ +
      ⟪vacuum.val,E (.inl j) 2 2 vacuum.val⟫_ℂ = 1
    norm_num [E_vacuum]
  have hn := (norm_inner_le_norm (𝕜:=ℂ) vacuum (P vacuum)).trans
    (mul_le_mul_of_nonneg_left (P.le_opNorm vacuum) (norm_nonneg _))
  rw [hv,norm_one,AntiWick.Infinite.vacuum_unit,one_mul,mul_one] at hn
  have norm_id (B : ↥neutral →L[ℂ] ↥neutral) : ‖B.adjoint * B‖ = ‖B‖ * ‖B‖ :=
    ContinuousLinearMap.norm_adjoint_comp_self B
  have hA := norm_id A
  have hP := norm_id P
  rw [ha] at hA
  rw [hp] at hP
  change ‖A‖ = 1
  nlinarith [norm_nonneg A]

private theorem norm_scaled {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (c : ℂ) (A : X →L[ℂ] X) : ‖c • A‖ = ‖c‖ * ‖A‖ := norm_smul _ _

theorem shearReadout_norm (j : Fin 5) : ‖shearReadout j‖ = 1 / 2 := by
  rw [shearReadout,norm_scaled,shear_pair_norm,norm_div,norm_neg,Complex.norm_I,mul_one]
  norm_num

#print axioms shearReadout_norm
#print axioms E_preserves_neutral
#print axioms shearMatrixUnit_adjoint
#print axioms shearMatrixUnit_norm
#print axioms shearMatrixUnit_mul
#print axioms shearReadout_selfAdjoint
#print axioms shearReadout_expect

end ADM.Quantum.Osgood.Fluct
