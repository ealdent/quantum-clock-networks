import GravFinite

/-! # Which coefficients can act on the spatially invariant quotient? -/
noncomputable section
namespace ADM.Quantum.GravStationary.Local
open TorusSpace Wheeler HJ Weight Polynomial
open Stationary (Critical)
open HalfFock (P)
open HalfFock.Variance
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2400

variable (u : Interaction) (r : Critical u)

theorem separating (c : P) (h : ∀ b : P, poly (c*b) = 0) : c = 0 := by
  have e := (poly_zero_iff _).mp (h (HalfFock.adj c)) 1
  have f : ∀ b : P, rescale 1 b = b :=
    fun b => HalfFock.ext (fun x => by rw [HalfFock.Variance.rescale_val,one_smul])
  rw [moment_apply,f,mul_comm] at e
  exact HalfFock.form_definite.mp e

theorem invariant (c : P) (h : ∀ Z : Vec R, ∀ p : P,
    poly (c * HalfFock.D Z p) = 0) :
    c = HalfFock.lit (c.val 0) := by
  apply invariant_constant
  intro Z
  apply separating
  intro b
  have e := poly_D Z (c*b)
  rwa [HalfFock.D_mul,map_add,h,add_zero] at e

/-- Only the spatial constraint images have to vanish after acting.
An inserted normal anywhere already has zero surface. -/
def respects (A : Operator u) : Prop :=
  ∀ Z p, universal u r (A (spatialOp u r Z p)) = 0

theorem at_profile {A : Operator u} (h : Built u r A) (d : respects u r A) (w : ℝ) :
    ∃ z : ℂ, ∀ p, physical u r w (A p) = z • physical u r w p := by
  obtain ⟨c,hc⟩ := rearrange u r h w 1
  simp only [one_mul] at hc
  have e : ∀ Z : Vec R, ∀ b : P, poly (c * HalfFock.D Z b) = 0 := by
    intro Z b
    obtain ⟨p,rfl⟩ := surface_surj u r w b
    rw [← spatial_at,← hc,← physical_at]
    exact (universal_zero_iff u r _).mp (d Z p) w
  refine ⟨c.val 0,fun p => ?_⟩
  rw [physical_at,hc,invariant c e,HalfFock.lit_mul,map_smul,physical_at,HalfFock.lit_val]
#print axioms separating
#print axioms invariant
#print axioms at_profile
end ADM.Quantum.GravStationary.Local
