import GowdyVolumeMovingTerms
import GowdyVolumeConvexBase

/-! # Moving-coordinate evolution on the full and cyclic invariant spaces -/
noncomputable section
namespace ADM.Gowdy.VolumeMoving
open VolumeGraph (fixed spacing spacing_pos square square_sa square_inner square_smul diff)
open VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

open VolumeGraph (compress compress_eq compress_sa compress_cont)
open ADM.Quantum.TorusUnitary
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {N : ℕ} [NeZero N] (A : VolumeGraph.Lattice N E)

def model : Model E where
  P _ := 0
  C := C A
  P_cont := continuous_const
  C_cont := C_cont A
  P_sa _ := by rw [IsSelfAdjoint,star_zero]
  C_sa := C_sa A
  C_pos := C_pos A

theorem model_P (b : ℝ) : (model A).P b = 0 := rfl

theorem model_C (b : ℝ) : (model A).C b = C A b := rfl

theorem modelSplit : VolumeConvex.Split (model A) (T A) (V A) :=
  ⟨model_P A,C_split A,T_sa A,V_sa A,T_pos A,V_pos A⟩

def physicalT := compress A (T A)
def physicalV := compress A (V A)

theorem physicalT_apply (x : fixed A) : (physicalT A x : E) = T A x :=
  compress_eq A (T A) (T_fixed A) x

theorem physicalV_apply (x : fixed A) : (physicalV A x : E) = V A x :=
  compress_eq A (V A) (V_fixed A) x

theorem physicalT_sa : IsSelfAdjoint (physicalT A) :=
  compress_sa A (T A) (T_fixed A) (T_sa A)

theorem physicalV_sa : IsSelfAdjoint (physicalV A) :=
  compress_sa A (V A) (V_fixed A) (V_sa A)

theorem physicalT_pos (x : fixed A) : 0 ≤ (⟪x,physicalT A x⟫_ℂ).re := by
  change 0 ≤ (⟪(x:E),(physicalT A x:E)⟫_ℂ).re
  rw [physicalT_apply]
  exact T_pos A x.val

theorem physicalV_pos (x : fixed A) : 0 ≤ (⟪x,physicalV A x⟫_ℂ).re := by
  change 0 ≤ (⟪(x:E),(physicalV A x:E)⟫_ℂ).re
  rw [physicalV_apply]
  exact V_pos A x.val

def physical : Model (fixed A) where
  P _ := 0
  C b := compress A (C A b)
  P_cont := continuous_const
  C_cont := (compress_cont A).comp (C_cont A)
  P_sa _ := by rw [IsSelfAdjoint,star_zero]
  C_sa b := compress_sa A (C A b) (C_fixed A b) (C_sa A b)
  C_pos b x := by
    change 0 ≤ (⟪(x:E),(compress A (C A b) x:E)⟫_ℂ).re
    rw [compress_eq A (C A b) (C_fixed A b)]
    exact C_pos A b x.val

theorem physical_P (b : ℝ) : (physical A).P b = 0 := rfl

theorem physical_C (b : ℝ) (x : fixed A) : ((physical A).C b x : E) = C A b x :=
  compress_eq A (C A b) (C_fixed A b) x

theorem physical_zero : (physical A).C 0 = (VolumeGraph.physical A).C 0 :=
  congrArg (compress A) (C_zero A)

theorem physical_split (b : ℝ) :
    (physical A).C b = physicalT A + Real.exp b ^ 2 • physicalV A := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  rw [physical_C,C_split,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    Submodule.coe_add,Submodule.coe_smul_of_tower,physicalT_apply,physicalV_apply]

theorem physicalSplit : VolumeConvex.Split (physical A) (physicalT A) (physicalV A) :=
  ⟨physical_P A,physical_split A,physicalT_sa A,physicalV_sa A,physicalT_pos A,physicalV_pos A⟩

theorem model_ham (k b : ℝ) : ham (model A) k b = k⁻¹ • C A b := by
  rw [ham,model_P,zero_add,model_C]

theorem ham_turn (k b : ℝ) (x : E) :
    A.turn (ham (model A) k b x) = ham (model A) k b (A.turn x) := by
  rw [model_ham,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ← Complex.coe_smul,map_smul,Complex.coe_smul,C_turn]

theorem U_turn (k a b : ℝ) (x : E) :
    A.turn (U (model A) k a b x) = U (model A) k a b (A.turn x) :=
  Path.map_evolve (A := path (model A) k⁻¹) (D := path (model A) k⁻¹)
    A.turn.toLinearIsometry.toContinuousLinearMap (ham_turn A k) 1 a b x

theorem U_fixed (k a b : ℝ) (x : E) (hx : x ∈ fixed A) :
    U (model A) k a b x ∈ fixed A := by
  rw [VolumeGraph.mem_fixed,U_turn,(VolumeGraph.mem_fixed A x).mp hx]

theorem physical_ham (k b : ℝ) (x : fixed A) :
    (ham (physical A) k b x : E) = ham (model A) k b x := by
  rw [model_ham,ham,physical_P,zero_add,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,Submodule.coe_smul_of_tower,physical_C]

theorem physical_U (k a b : ℝ) (x : fixed A) :
    (U (physical A) k a b x : E) = U (model A) k a b x :=
  Path.map_evolve (A := path (physical A) k⁻¹) (D := path (model A) k⁻¹)
    (fixed A).subtypeL (physical_ham A k) 1 a b x


#print axioms model
#print axioms model_P
#print axioms model_C
#print axioms modelSplit
#print axioms physicalT
#print axioms physicalV
#print axioms physicalT_apply
#print axioms physicalV_apply
#print axioms physicalT_sa
#print axioms physicalV_sa
#print axioms physicalT_pos
#print axioms physicalV_pos
#print axioms physical
#print axioms physical_P
#print axioms physical_C
#print axioms physical_zero
#print axioms physical_split
#print axioms physicalSplit
#print axioms model_ham
#print axioms ham_turn
#print axioms U_turn
#print axioms U_fixed
#print axioms physical_ham
#print axioms physical_U
end ADM.Gowdy.VolumeMoving
