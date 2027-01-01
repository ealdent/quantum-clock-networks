import GowdyVolumeUVSignal
import GowdyVolumeUVGlueChar

/-! # The weak interference response forces exact locality on the signed momentum line -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
variable {w a b t k : ℝ} {n : ℕ}


open VolumeUVDirect (constLift constLift_ae)
open History (Kin)
open MeasureTheory Set
open Product (site)
variable {U : ℝ → ℝ → Op State} {S : Set ℝ} {T : State →L[ℂ] State}


theorem cancel_left (p : ℝ) (x y : State) :
    (∫ k : ℝ, (2-phase (p/k))⁻¹ * ⟪divisor (-p) x k,y k⟫_ℂ) = ⟪x,y⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [divisor_ae (-p) x] with k h
  rw [h,inner_smul_left,divisor_conj,inv_mul_cancel_left₀ (divisor_ne p k)]

theorem cancel_right (p : ℝ) (x y : State) :
    (∫ k : ℝ, (2-phase (p/k))⁻¹ * ⟪x k,divisor p y k⟫_ℂ) = ⟪x,y⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [divisor_ae p y] with k h
  rw [h,inner_smul_right,inv_mul_cancel_left₀ (divisor_ne p k)]

def Responds (T : State →L[ℂ] State) (p : ℝ) : Prop :=
  ∀ x y : State, (∫ k : ℝ, (2-phase (p/k))⁻¹ * ⟪x k,T y k⟫_ℂ) =
    ∫ k : ℝ, (2-phase (p/k))⁻¹ * ⟪ContinuousLinearMap.adjoint T x k,y k⟫_ℂ

theorem Responds.signal_eq {p : ℝ} (h : Responds T p) (y : State) :
    T (signal p y) = signal p (T y) := by
  have he : T (divisor p y) = divisor p (T y) := by
    apply ext_inner_left ℂ
    intro x
    have hv := h (divisor (-p) x) (divisor p y)
    rw [cancel_left,cancel_right,ContinuousLinearMap.adjoint_inner_left,divisor_flip] at hv
    exact hv
  simp only [divisor,map_sub,map_smul] at he
  exact sub_right_inj.mp he

theorem signal_comm_neg {p : ℝ} (h : ∀ x, T (signal p x) = signal p (T x)) (y : State) :
    T (signal (-p) y) = signal (-p) (T y) := by
  have he (x : State) : signal p (signal (-p) x) = x := by simpa using signal_neg (-p) x
  apply (signal p).injective
  rw [← h,he,he]

theorem responds_local (h : ∀ p : ℝ, 0 < p → Responds T p ∨ Responds T (-p))
    (S : Set ℝ) (hS : MeasurableSet S) (x : State) :
    T (ArealWindow.event hS x) = ArealWindow.event hS (T x) := by
  have hp (p : ℝ) (hpos : 0 < p) (x : State) : T (signal p x) = signal p (T x) := by
    rcases h p hpos with hh|hh
    · exact hh.signal_eq x
    · simpa only [neg_neg] using signal_comm_neg hh.signal_eq x
  have ha (p : ℝ) (x : State) : T (signal p x) = signal p (T x) := by
    rcases lt_trichotomy p 0 with hh|rfl|hh
    · simpa only [neg_neg] using signal_comm_neg (hp (-p) (neg_pos.mpr hh)) x
    · have hz (z : State) : signal 0 z = z := by
        apply Lp.ext
        filter_upwards [signal_ae 0 z] with k hk
        rw [hk,zero_div,phase_zero,one_smul]
      rw [hz,hz]
    · exact hp p hh x
  refine VolumeUVDirect.char_local T ?_ S hS x
  intro p y z
  rw [← signal_inner,← signal_inner,ContinuousLinearMap.adjoint_inner_left,ha]

#print axioms cancel_left
#print axioms cancel_right
#print axioms Responds.signal_eq
#print axioms signal_comm_neg
#print axioms responds_local

end ADM.Gowdy.VolumeUV.Rigidity
