import SliceFluxNormalMark

/-! # Conformal flat-slicing de Sitter graph with its actual scale law -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum

set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}


open HJ.Flow

/-- Scale factor on a graph of proper times. -/
def scaleFactor (c : ℝ) (τ : R) : R :=
  ⟨fun x => size c (eval x τ), (contDiff_const.mul (smooth τ)).exp,
    fun i x => congrArg (size c) (periodic τ i x)⟩

/-- Reciprocal scale as a function of conformal time. The H=0 clock
uses η=t and a=1, as in the underlying mode convention. -/
def reciprocalScale (c : ℝ) (T : R) : R :=
  if hubble c = 0 then 1 else (-hubble c) • T

def reciprocalSlope (c : ℝ) : R := (-hubble c) • (1:R)

theorem scale_match (c : ℝ) (τ : R) :
    scaleFactor c τ * reciprocalScale c (conformal c τ) = 1 := by
  apply eval_ext
  intro x
  rw [map_mul,map_one]
  change size c (eval x τ) * _ = 1
  by_cases hc : hubble c = 0
  · rw [reciprocalScale,if_pos hc,map_one,size,hc,zero_mul,Real.exp_zero,one_mul]
  rw [reciprocalScale,if_neg hc,map_smul,smul_eq_mul,conformal_eval,DeSitter.eta,if_neg hc]
  have hp := size_pos c (eval x τ)
  field_simp

theorem reciprocalScale_pos (c : ℝ) (τ : R) (x : Point) :
    0 < eval x (reciprocalScale c (conformal c τ)) := by
  have he := congrArg (eval x) (scale_match c τ)
  rw [map_mul,map_one] at he
  have hp : 0 < eval x (scaleFactor c τ) := size_pos _ _
  exact pos_of_mul_pos_right (he.symm ▸ zero_lt_one) hp.le

theorem scale_line (c : ℝ) (T D : R) (s : ℝ) :
    reciprocalScale c (T+s • D) = reciprocalScale c T + s • (reciprocalSlope c * D) := by
  apply eval_ext
  intro x
  by_cases hc : hubble c = 0 <;>
    simp [reciprocalScale,reciprocalSlope,hc,smul_eq_mul]
  ring

theorem scale_jet {U : ℝ → R} {D : R} (hu : JetVariation U D) (c : ℝ) :
    JetVariation (fun s => reciprocalScale c (U s)) (reciprocalSlope c * D) := by
  by_cases hc : hubble c = 0
  · simpa only [reciprocalScale,reciprocalSlope,hc,if_pos,neg_zero,_root_.zero_smul,zero_mul]
      using JetVariation.const (1:R)
  simpa only [reciprocalScale,reciprocalSlope,if_neg hc,smul_mul_assoc,one_mul] using
    hu.smul (-hubble c)

theorem physical_affine (c : ℝ) (T M N : R) :
    Tangent T (reciprocalScale c T) (reciprocalSlope c) M N
      (deformHeight T (reciprocalScale c T) M)
      (fun s => reciprocalScale c (deformHeight T (reciprocalScale c T) M s))
      (deformLapse T (reciprocalScale c T) M N) := by
  simp only [deformHeight,scale_line]
  exact affine T _ _ M N

theorem scale_near (c : ℝ) (τ D : R) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ x, 0 < eval x (reciprocalScale c (conformal c τ + s • D)) := by
  apply (scale_jet (JetVariation.line (conformal c τ) D) c).base.positive
  simpa only [_root_.zero_smul,add_zero] using reciprocalScale_pos c τ

def physicalSecond (c : ℝ) (T M N : R) (x : Point) (s : ℝ) :=
  let W := reciprocalScale c T
  let U := deformHeight T W M s
  readVector (marked U (reciprocalScale c U) (deformLapse T W M N s))
    (trail (v T W M) s x)

theorem physical_bracket (h : Spacelike T) (c : ℝ) (M N : R) (x : Point) :
    HasDerivAt (fun s => physicalSecond c T M N x s - physicalSecond c T N M x s)
      (readVector (tangent T (shift T (reciprocalScale c T) M N)) x) 0 :=
  commutator h (physical_affine c T M N) (physical_affine c T N M)
    (trail_tracks _) (trail_tracks _) x

theorem physical_inverse (c : ℝ) {τ : R} (h : Spacelike (conformal c τ)) (i j : I) :
    ∑ k, up (conformal c τ) (reciprocalScale c (conformal c τ)) i k *
      down (conformal c τ) (scaleFactor c τ) k j = if i=j then 1 else 0 :=
  inverse h (scale_match c τ) i j

#print axioms scale_match
#print axioms scale_jet
#print axioms scale_near
#print axioms physical_bracket
#print axioms physical_inverse
end ADM.Slice.GraphFlux.ProperNormal
