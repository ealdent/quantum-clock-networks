import SliceEndpointTwoSiteBase
import SliceSlope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Periodic lapse plateaus and independent realization of two arbitrary jets -/
noncomputable section
namespace ADM.Slice.Endpoint.TwoSite

open Filter Set ContinuousMeter Pair
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {F : Ω → Frame} {D : Readout Ω E}
  {x y : X} {P Q : X → ℝ} {A U : Surface} {μ ν : V →L[ℝ] ℝ}
  {𝒟 : Submodule ℂ (Surface → E)} {K L : Module.End ℂ ↥𝒟} {h : ℝ}

def periodic {W : Type} (R : X → W) : Prop :=
  ∀ i : Fin 3, Function.Periodic R ((2 * Real.pi) • TorusSpace.axis i)

/-- This mask is constant on a neighborhood of either site. -/
def mask (x y : X) (i : Fin 3) (p : X) : ℝ :=
  Real.smoothTransition (2 * ((1 - Real.cos (p i - y i)) / (1 - Real.cos (x i - y i))) - 1/2)

theorem mask_pulses {i : Fin 3} (hi : Real.cos (x i - y i) ≠ 1) :
    Pulses (mask x y i) (1 - mask x y i) x y := by
  let R := fun p : X =>
    2 * ((1 - Real.cos (p i - y i)) / (1 - Real.cos (x i - y i))) - 1/2
  have hd : ContDiff ℝ ∞ R := by
    unfold R
    apply ContDiff.sub _ contDiff_const
    apply ContDiff.mul contDiff_const
    apply ContDiff.div_const
    fun_prop
  have hl : ∀ᶠ p in 𝓝 x, 1 < R p := by
    apply hd.continuous.continuousAt.eventually (lt_mem_nhds _)
    norm_num [R,div_self (sub_ne_zero.mpr hi.symm)]
  have hr : ∀ᶠ p in 𝓝 y, R p < 0 := by
    apply hd.continuous.continuousAt.eventually (gt_mem_nhds _)
    norm_num [R]
  have hl' : ∀ᶠ p in 𝓝 x, mask x y i p = 1 :=
    hl.mono fun _ h => Real.smoothTransition.one_of_one_le h.le
  have hr' : ∀ᶠ p in 𝓝 y, mask x y i p = 0 :=
    hr.mono fun _ h => Real.smoothTransition.zero_of_nonpos h.le
  have hs : ContDiff ℝ ∞ (mask x y i) := Real.smoothTransition.contDiff.comp hd
  exact ⟨hs,contDiff_const.sub hs,hl',hl'.mono (fun p h => by simp [h]),
    hr',hr'.mono (fun p h => by simp [h])⟩

theorem pulses_exist (h : SlopeSeparated x y) :
    ∃ P Q, Pulses P Q x y ∧ periodic P ∧ periodic Q := by
  obtain ⟨i,hi⟩ := h
  have hp : periodic (mask x y i) := by
    intro j p
    by_cases hj : j = i
    · simp [mask,TorusSpace.axis,hj,add_sub_right_comm,Real.cos_add_two_pi]
    · simp [mask,TorusSpace.axis,hj]
  exact ⟨_,_,mask_pulses hi,hp,fun j p => by simp [hp j p]⟩

/-- Smooth periodic function with prescribed derivative at its center. -/
def germ (x : X) (z : Jet) (p : X) : V :=
  z.1 + z.2 (fun i => Real.sin (p i - x i))

theorem germ_smooth (x : X) (z : Jet) : ContDiff ℝ ∞ (germ x z) := by
  unfold germ
  fun_prop

theorem germ_jet (x : X) (z : Jet) : jet (germ x z) x = z := by
  have hd : HasFDerivAt (fun p : X => fun i => Real.sin (p i - x i))
      (ContinuousLinearMap.id ℝ X) x := by
    apply hasFDerivAt_pi''
    intro i
    simpa only [sub_self,Real.cos_zero,one_smul,ContinuousLinearMap.comp_id] using
      ((hasFDerivAt_apply (𝕜:=ℝ) i x).sub_const (x i)).sin
  have hg : HasFDerivAt (germ x z) z.2 x := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, germ] using
      (z.2.hasFDerivAt.comp x hd).const_add z.1
  apply Prod.ext _ hg.fderiv
  have hz : (fun i => Real.sin (x i - x i)) = (0:X) := by funext i; simp
  simp only [jet,germ,hz,map_zero,add_zero]

theorem germ_periodic (x : X) (z : Jet) : periodic (germ x z) := by
  intro j p
  unfold germ
  congr 2
  funext i
  by_cases hj : j = i
  · simp [TorusSpace.axis,hj,add_sub_right_comm,Real.sin_add_two_pi]
  · simp [TorusSpace.axis,hj]

def realize (P Q : X → ℝ) (x y : X) (z w : Jet) (p : X) :=
  P p • germ x z p + Q p • germ y w p

theorem realize_smooth (hp : Pulses P Q x y) (z w : Jet) :
    ContDiff ℝ ∞ (realize P Q x y z w) :=
  (hp.smooth₁.smul (germ_smooth x z)).add (hp.smooth₂.smul (germ_smooth y w))

theorem realize_periodic (hP : periodic P) (hQ : periodic Q) (x y : X) (z w : Jet) :
    periodic (realize P Q x y z w) := by
  intro i p
  rw [realize,hP i p,hQ i p,germ_periodic x z i p,germ_periodic y w i p,realize]

theorem realize_jets (hp : Pulses P Q x y) (z w : Jet) :
    jet (realize P Q x y z w) x = z ∧ jet (realize P Q x y z w) y = w := by
  have hx : realize P Q x y z w =ᶠ[𝓝 x] germ x z := by
    filter_upwards [hp.left₁,hp.left₂] with p h₁ h₂
    simp [realize,h₁,h₂]
  have hy : realize P Q x y z w =ᶠ[𝓝 y] germ y w := by
    filter_upwards [hp.right₁,hp.right₂] with p h₁ h₂
    simp [realize,h₁,h₂]
  exact ⟨Eq.trans (b:=jet (germ x z) x) (Prod.ext hx.eq_of_nhds hx.fderiv_eq) (germ_jet x z),
    Eq.trans (b:=jet (germ y w) y) (Prod.ext hy.eq_of_nhds hy.fderiv_eq) (germ_jet y w)⟩

#print axioms pulses_exist
#print axioms realize_smooth
#print axioms realize_periodic
#print axioms realize_jets
end ADM.Slice.Endpoint.TwoSite
