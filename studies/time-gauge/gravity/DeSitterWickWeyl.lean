import DeSitterWickSteps

/-! # From coherent matrix elements to strong Weyl derivatives
A continuous integral of the candidate derivative agrees with the
orbit difference on the total family of coherent vectors. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)

open Weyl Operator
open Triad (Side)

variable (b : Side) (q p : ℝ)

def along (t : ℝ) := b.pick (t*q) (t*p)

def displace (t : ℝ) := W₂ (along b q p t)

theorem displace_cont (x : H₂) : Continuous (fun t => displace b q p t x) := by
  let z := along b q p
  refine pair_continuous (A := fun t => W (z t).q (z t).p) (B := fun t => W (z t).r (z t).s)
    (fun y => continuous_iff_continuousAt.mpr fun t => W_tendsto ?_ ?_ y)
    (fun y => continuous_iff_continuousAt.mpr fun t => W_tendsto ?_ ?_ y) x
  all_goals
    apply Continuous.tendsto
    cases b <;> simp only [z,along,Side.pick] <;> fun_prop

theorem displace_zero (x : H₂) : displace b q p 0 x = x := by
  refine coherent_total.ext (A := displace b q p 0) (B := LinearIsometryEquiv.refl ℂ H₂)
    ?_ x
  intro z
  cases b <;> simp [displace,along,Side.pick,W₂_coherent,Weyl.Label.symp,
    Weyl.Label.plus,Weyl.phase_zero]

theorem displace_add (t h : ℝ) (x : H₂) :
    displace b q p (t+h) x = displace b q p t (displace b q p h x) := by
  refine coherent_total.ext (A := displace b q p (t+h))
    (B := (displace b q p h).trans (displace b q p t)) ?_ x
  intro z
  simp only [LinearIsometryEquiv.trans_apply,displace,W₂_coherent,map_smul,smul_smul,
    ← Weyl.phase_add]
  congr 2
  · cases b <;> simp only [Weyl.Label.symp,Weyl.Label.plus,along,Side.pick] <;> ring
  · cases b <;> simp only [Weyl.Label.plus,along,Side.pick,Weyl.Label.mk.injEq] <;>
      exact ⟨by ring,by ring,by ring,by ring⟩

def moved (t : ℝ) (z : Weyl.Label) := Weyl.Label.plus (along b q p (-t)) z

def cocycle (t : ℝ) (z : Weyl.Label) := Weyl.phase (Weyl.Label.symp (along b q p (-t)) z/2)

theorem displace_inner (t : ℝ) (x : H₂) (z : Weyl.Label) :
    ⟪displace b q p t x,coherent z⟫_ℂ =
      cocycle b q p t z * ⟪x,coherent (moved b q p t z)⟫_ℂ := by
  rw [← (displace b q p (-t)).inner_map_map,← displace_add,neg_add_cancel,displace_zero]
  rw [displace,W₂_coherent,inner_smul_right]
  rfl

theorem weak_at {x d : H₂}
    (h : ∀ z, HasDerivAt (fun t => ⟪displace b q p t x,coherent z⟫_ℂ)
      ⟪d,coherent z⟫_ℂ 0) (z : Weyl.Label) (t : ℝ) :
    HasDerivAt (fun r => ⟪displace b q p r x,coherent z⟫_ℂ)
      ⟪displace b q p t d,coherent z⟫_ℂ t := by
  have h₀ := (h (moved b q p t z)).const_mul (cocycle b q p t z)
  rw [displace_inner b q p t d]
  have hs := HasDerivAt.comp_sub_const t t (f := fun r =>
    cocycle b q p t z * ⟪displace b q p r x,coherent (moved b q p t z)⟫_ℂ)
    (by rw [sub_self]; exact h₀)
  exact hs.congr_of_eventuallyEq (Eventually.of_forall fun a => by
    dsimp only
    rw [← displace_inner,← displace_add,show t + (a-t) = a by ring])

theorem strong_of_coherent {x d : H₂}
    (h : ∀ z, HasDerivAt (fun t => ⟪displace b q p t x,coherent z⟫_ℂ)
      ⟪d,coherent z⟫_ℂ 0) :
    HasDerivAt (fun t => displace b q p t x) d 0 := by
  let F := fun t => ∫ a in (0:ℝ)..t, displace b q p a d
  have ht := displace_cont b q p d
  have hd (t : ℝ) : HasDerivAt F (displace b q p t d) t :=
    intervalIntegral.integral_hasDerivAt_right (ht.intervalIntegrable 0 t)
      ht.stronglyMeasurable.stronglyMeasurableAtFilter ht.continuousAt
  have he (t : ℝ) : displace b q p t x = F t + x := by
    apply Circular.coherent_ext
    intro z
    let f := fun r => ⟪displace b q p r x,coherent z⟫_ℂ - ⟪F r,coherent z⟫_ℂ
    have he' (r : ℝ) : HasDerivAt f 0 r := by
      have h₁ := (hd r).inner ℂ (hasDerivAt_const r (coherent z))
      simpa only [inner_zero_right,zero_add,sub_self,f] using
        (weak_at b q p h z r).sub h₁
    have hc := is_const_of_deriv_eq_zero (fun r => (he' r).differentiableAt)
      (fun r => (he' r).deriv) t 0
    have hf : F 0 = 0 := by simp [F]
    simp only [f,hf,displace_zero,inner_zero_left,sub_zero] at hc
    rw [inner_add_left,add_comm]
    exact sub_eq_iff_eq_add.mp hc
  have g := (hd 0).add_const x
  rw [displace_zero] at g
  exact g.congr_of_eventuallyEq (Eventually.of_forall he)

#print axioms displace_cont
#print axioms displace_inner
#print axioms strong_of_coherent
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
