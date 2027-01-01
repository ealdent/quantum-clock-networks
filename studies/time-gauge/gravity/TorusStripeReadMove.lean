import TorusStripeReadInterval
import TorusDefectDuhamel

/-! # A norm estimate for a clock transported by the exact unitary evolution -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode embed neutral)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusQuantum (Mode)
open Clip (Window)
variable {s a H p : ℝ} {u : Atlas s (-4*H)} {d : State}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site}
open Osgood
open AntiWick (Invariant turn)
open AntiWick.Infinite.Packet.Chart (canonical)
open AntiWick.Infinite
variable {α : Labels} {D : Detector} {P : Probe (Mode S)}
  {f : Labels → ℝ} {g : (Mode S → ℂ) → ℝ} {r : ℝ}

variable {ψ : Preparation}

namespace Motion
open TorusUnitary (Path)
attribute [local instance] TorusUnitary.Path.realE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem exchange (A : Path E) (R : E →L[ℂ] E) (x : E) (l t : ℝ) :
    HasDerivAt (fun y => A.U l⁻¹ y 0 (R (A.U l⁻¹ 0 y x)))
      (A.U l⁻¹ t 0 (Osgood.bracket l (A.H t) R (A.U l⁻¹ 0 t x))) t := by
  let L := (ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ
  have e := L.hasFDerivAt.comp_hasDerivAt t (Clip.Defect.exchange A R l⁻¹ 0 0 t)
  have h : R * A.generator l⁻¹ t - A.generator l⁻¹ t * R = Osgood.bracket l (A.H t) R := by
    simp only [Path.generator,Osgood.bracket,Complex.ofReal_inv,div_eq_mul_inv,
      neg_mul,neg_smul,mul_neg,neg_mul,sub_neg_eq_add,smul_mul_assoc,mul_smul_comm,smul_sub]
    abel
  rw [h] at e
  exact e

theorem motion (A : Path E) (R : E →L[ℂ] E) (x : E) (l D : ℝ) {δ ε : ℝ} (hd : 0 < δ)
    (hb : ∀ y ∈ Set.Icc (-δ) δ,
      ‖Osgood.bracket l (A.H y) R (A.U l⁻¹ 0 y x) - (D:ℂ) • A.U l⁻¹ 0 y x‖ ≤ ε)
    {t : ℝ} (ht : t ∈ Set.Icc (-δ) δ) :
    ‖R (A.U l⁻¹ 0 t x) - ((t*D:ℝ):ℂ) • A.U l⁻¹ 0 t x‖ ≤ ‖R x‖ + ε * |t| := by
  let G := fun y => A.U l⁻¹ y 0 (R (A.U l⁻¹ 0 y x)) - ((y*D:ℝ):ℂ) • x
  let F := fun y => A.U l⁻¹ y 0 (Osgood.bracket l (A.H y) R (A.U l⁻¹ 0 y x)) - (D:ℂ) • x
  have hg (y : ℝ) : HasDerivAt G (F y) y := by
    have hr := ((hasDerivAt_id' y).mul_const D).ofReal_comp
    rw [one_mul] at hr
    exact (exchange A R x l y).sub (hr.smul_const x)
  have hf : ∀ y ∈ Set.Icc (-δ) δ, ‖F y‖ ≤ ε := by
    intro y hy
    have he := hb y hy
    rw [← A.U_norm l⁻¹ y 0,map_sub,map_smul,A.U_inverse] at he
    exact he
  have hq := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hg y).hasDerivWithinAt) hf (convex_Icc _ _)
    (show (0:ℝ) ∈ Set.Icc (-δ) δ from ⟨by linarith,hd.le⟩) ht
  rw [sub_zero,Real.norm_eq_abs] at hq
  have hz : G 0 = R x := by simp [G,Path.U_self]
  rw [← A.U_norm l⁻¹ t 0,map_sub,map_smul,A.U_inverse]
  change ‖G t‖ ≤ _
  rw [← hz,add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hq le_rfl)
end Motion

#print axioms Motion.exchange
#print axioms Motion.motion

end ADM.Quantum.TorusAtlas.Stripe
