import GowdyVolumeGraphTurn

/-! # Dynamics on the cyclic translation-invariant Hilbert space -/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {N : ℕ} [NeZero N] (A : Lattice N E)

theorem P_fixed (x : E) (h : x ∈ fixed A) : P A x ∈ fixed A := by
  rw [mem_fixed,P_turn,(mem_fixed A x).mp h]

theorem C_fixed (b : ℝ) (x : E) (h : x ∈ fixed A) : C A b x ∈ fixed A := by
  rw [mem_fixed,C_turn,(mem_fixed A x).mp h]

theorem U_fixed (k a b : ℝ) (x : E) (h : x ∈ fixed A) :
    U (model A) k a b x ∈ fixed A := by
  rw [mem_fixed,U_turn,(mem_fixed A x).mp h]

def compress (B : E →L[ℂ] E) : fixed A →L[ℂ] fixed A :=
  (fixed A).orthogonalProjection.comp (B.comp (fixed A).subtypeL)

theorem compress_eq (B : E →L[ℂ] E) (h : ∀ x, x ∈ fixed A → B x ∈ fixed A) (x : fixed A) :
    (compress A B x : E) = B x := by
  let y : fixed A := ⟨B x,h x x.property⟩
  exact congrArg Subtype.val (Submodule.orthogonalProjection_mem_subspace_eq_self y)

theorem compress_sa (B : E →L[ℂ] E) (h : ∀ x, x ∈ fixed A → B x ∈ fixed A)
    (hs : IsSelfAdjoint B) : IsSelfAdjoint (compress A B) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪(compress A B x : E), (y : E)⟫_ℂ = ⟪(x : E), (compress A B y : E)⟫_ℂ
  rw [compress_eq A B h,compress_eq A B h]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs x.val y.val

theorem compress_cont : Continuous (compress A) := by
  unfold compress
  exact continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

def physical : Model (fixed A) where
  P _ := compress A (P A)
  C b := compress A (C A b)
  P_cont := continuous_const
  C_cont := (compress_cont A).comp (C_cont A)
  P_sa _ := compress_sa A (P A) (P_fixed A) (P_sa A)
  C_sa b := compress_sa A (C A b) (C_fixed A b) (C_sa A b)
  C_pos b x := by
    change 0 ≤ (⟪(x : E),(compress A (C A b) x : E)⟫_ℂ).re
    rw [compress_eq A (C A b) (C_fixed A b)]
    exact C_pos A b x.val

theorem physical_P (b : ℝ) (x : fixed A) : ((physical A).P b x : E) = P A x :=
  compress_eq A (P A) (P_fixed A) x

theorem physical_C (b : ℝ) (x : fixed A) : ((physical A).C b x : E) = C A b x :=
  compress_eq A (C A b) (C_fixed A b) x

theorem physical_ham (k t : ℝ) (x : fixed A) :
    (ham (physical A) k t x : E) = ham (model A) k t x := by
  rw [ham,ham,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,Submodule.coe_add,
    Submodule.coe_smul_of_tower,physical_P,physical_C]
  rfl

theorem physical_U (k a b : ℝ) (x : fixed A) :
    (U (physical A) k a b x : E) = U (model A) k a b x :=
  Path.map_evolve (A := path (physical A) k⁻¹) (D := path (model A) k⁻¹)
    (fixed A).subtypeL (physical_ham A k) 1 a b x

#print axioms P_fixed
#print axioms C_fixed
#print axioms U_fixed
#print axioms compress
#print axioms compress_eq
#print axioms compress_sa
#print axioms compress_cont
#print axioms physical
#print axioms physical_P
#print axioms physical_C
#print axioms physical_ham
#print axioms physical_U

end ADM.Gowdy.VolumeGraph
