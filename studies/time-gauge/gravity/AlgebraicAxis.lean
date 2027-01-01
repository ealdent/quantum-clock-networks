import AlgebraicSpatial
import AlgebraicForms

/-! # A single coordinate direction already rules out a nonzero shift-invariant dual -/
noncomputable section
namespace ADM.Quantum.Algebraic
open TorusSpace Wheeler HJ FieldTest
open scoped InnerProductSpace
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 215000

def along (t : R) := D (axisX t)

theorem Clear.fixed {B : R} {p : Wave} (h : Clear B p) (f : R) :
    along (B^2 * f) p = 0 := by
  apply h
  refine within_axis (fun s hs => ?_)
  rw [sq,← mul_assoc,← mul_assoc,hs,zero_mul,zero_mul]

theorem cancel_trace (B a : R) :
    chart.d 0 (sn 0) * (B^2 * sn 0 * a + chart.d 0 (B^2 * sn 0)) +
    chart.d 0 (cs 0) * (B^2 * cs 0 * a + chart.d 0 (B^2 * cs 0)) = B^2 := by
  simp only [d_sn,d_cs,ite_true,Derivation.leibniz,smul_eq_mul]
  calc
    _ = B^2 * (sn 0 ^ 2 + cs 0 ^ 2) := by ring
    _ = _ := by rw [circle,mul_one]

variable (B : R) (p : Wave)
def AxisFree : Prop := along (B^2 * sn 0) p = 0 ∧ along (B^2 * cs 0) p = 0

theorem axis_action (h : AxisFree B p) :
    along (B^2 * sn 0) (mult (connectionTest (sn 0)) p) +
    along (B^2 * cs 0) (mult (connectionTest (cs 0)) p) =
    (Complex.I * (avg (B^2):ℂ)) • p := by
  apply Subtype.ext
  funext z
  rw [Submodule.coe_add,Pi.add_apply,along,along,D,D,
    shift_action _ _ _ _ h.1,shift_action _ _ _ _ h.2,probe_rate,probe_rate,
    ← mul_add,← add_mul,← Complex.ofReal_add,← neg_add,← map_add,cancel_trace,
    Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
  push_cast
  ring

theorem axis_mem (h : AxisFree B p) (hb : 0 < avg (B^2)) (W : Submodule ℂ Wave)
    (hs : ∀ q, along (B^2 * sn 0) q ∈ W) (hc : ∀ q, along (B^2 * cs 0) q ∈ W) : p ∈ W := by
  have e := W.add_mem (hs (mult (connectionTest (sn 0)) p))
    (hc (mult (connectionTest (cs 0)) p))
  rw [axis_action B p h] at e
  have hn : Complex.I * (avg (B^2):ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne')
  have v := W.smul_mem (Complex.I * (avg (B^2):ℂ))⁻¹ e
  rwa [smul_smul,inv_mul_cancel₀ hn,one_smul] at v

theorem axis_exhausts (W : Submodule ℂ Wave) (h : ∀ t q, along t q ∈ W) : W = ⊤ := by
  apply eq_top_iff.mpr
  intro q _
  exact exhaust W (fun b hb r hr =>
    axis_mem b r ⟨hr.fixed _,hr.fixed _⟩ hb W (h _) (h _)) q

theorem axis_dual {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (l : Wave →ₗ[ℂ] Y) (h : ∀ t q, l (along t q) = 0) : l = 0 :=
  LinearMap.ker_eq_top.mp (axis_exhausts _ h)

theorem spatial_dual {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (l : Wave →ₗ[ℂ] Y) (h : ∀ X q, l (D X q) = 0) : l = 0 :=
  axis_dual l (fun t => h (axisX t))

variable {σ : ℂ →+* ℂ} (F : Wave →ₛₗ[σ] Wave →ₗ[ℂ] ℂ)

theorem axis_pairing (h : ∀ t r, along t r = 0 → ∀ w, F r (along t w) = 0) : F = 0 := by
  apply simultaneous F
  intro b hb r q hr hq
  exact axis_mem b q ⟨hq.fixed _,hq.fixed _⟩ hb (LinearMap.ker (F r))
    (h _ _ (hr.fixed _)) (h _ _ (hr.fixed _))

theorem spatial_pairing (h : ∀ X r w, F (D X r) w = F r (D X w)) : F = 0 := by
  apply axis_pairing F
  intro t r hr w
  rw [along] at hr ⊢
  rw [← h,hr,map_zero,LinearMap.zero_apply]

#print axioms Clear.fixed
#print axioms cancel_trace
#print axioms axis_action
#print axioms axis_mem
#print axioms axis_exhausts
#print axioms axis_dual
#print axioms spatial_dual
#print axioms axis_pairing
#print axioms spatial_pairing
end ADM.Quantum.Algebraic
