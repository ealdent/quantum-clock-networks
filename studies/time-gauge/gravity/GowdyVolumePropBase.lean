import TorusUnitaryUniform
import GowdyHistoryAction
import GowdyArealSumUnitary

/-! # Operator-valued log-area evolution at fixed signed scale

The interaction includes its factor of 2π. The term −3k/4 is removed
in this frame. No commutation between the two terms or between different
times is required. Only the wave-space generators are bounded.
-/
noncomputable section
namespace ADM.Gowdy.VolumeProp
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

structure Model (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  P : ℝ → E →L[ℂ] E
  C : ℝ → E →L[ℂ] E
  P_cont : Continuous P
  C_cont : Continuous C
  P_sa : ∀ t, IsSelfAdjoint (P t)
  C_sa : ∀ t, IsSelfAdjoint (C t)
  C_pos : ∀ t x, 0 ≤ (⟪x,C t x⟫_ℂ).re

variable (A : Model E)

/-- The parameter r stands for the reciprocal of the signed scale. -/
def path (r : ℝ) : ADM.Quantum.TorusUnitary.Path E where
  H t := A.P t + r • A.C t
  continuous := A.P_cont.add (continuous_const.smul A.C_cont)
  hermitian t := (A.P_sa t).add (IsSelfAdjoint.smul (show IsSelfAdjoint r from rfl) (A.C_sa t))

def ham (k t : ℝ) : E →L[ℂ] E := A.P t + k⁻¹ • A.C t

theorem ham_sa (k t : ℝ) : IsSelfAdjoint (ham A k t) := (path A k⁻¹).hermitian t

/-- The value at k = 0 uses the extension 0⁻¹ = 0. -/
def U (k a b : ℝ) : Op E := (path A k⁻¹).evolve 1 a b

theorem self (k a : ℝ) (x : E) : U A k a a x = x :=
  (path A k⁻¹).evolve_self 1 a x

theorem comp (k a b c : ℝ) (x : E) : U A k b c (U A k a b x) = U A k a c x :=
  (path A k⁻¹).cocycle 1 a b c x

theorem reverse (k a b : ℝ) : (U A k a b).symm = U A k b a :=
  (path A k⁻¹).evolve_symm 1 a b

theorem derivative (k a b : ℝ) (x : E) :
    HasDerivAt (fun t => U A k a t x) ((-Complex.I) • ham A k b (U A k a b x)) b := by
  simpa only [Complex.ofReal_one,mul_one] using (path A k⁻¹).evolve_derivative 1 a b x

theorem schrodinger (k a b : ℝ) (x : E) :
    Complex.I • deriv (fun t => U A k a t x) b =
      A.P b (U A k a b x) + (k:ℂ)⁻¹ • A.C b (U A k a b x) := by
  rw [(derivative A k a b x).deriv,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul,
    ham,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ← Complex.ofReal_inv,Complex.coe_smul]

#print axioms Model
#print axioms path
#print axioms ham
#print axioms ham_sa
#print axioms U
#print axioms self
#print axioms comp
#print axioms reverse
#print axioms derivative
#print axioms schrodinger

end ADM.Gowdy.VolumeProp
