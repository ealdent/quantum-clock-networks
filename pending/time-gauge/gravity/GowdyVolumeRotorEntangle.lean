import GowdyVolumeRotorScale
import GowdyVolumeRotorMinor

/-! # Entanglement for every nonzero signed-scale packet

A nonzero transverse component of C gives a nonzero first variation
of a product minor on the reciprocal-scale domain. The bounded scale
filter transfers this obstruction to every nonzero L² packet.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History MeasureTheory Filter ArealFourier VolumeProp
open scoped InnerProductSpace Topology
set_option maxHeartbeats 990000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (B : Model E) {f g : Weyl.H} {x : E}

theorem tensor_rate (hfg : Reciprocal f g) (x : E) (a : ℝ) :
    HasDerivAt (fun t => (dynamics B).U a t (tensor f x))
      ((-Complex.I) • (tensor f (B.P a x) + tensor g (B.C a x))) a := by
  have h := dynamics_derivative B a a (hfg.tensor_eq x)
  rw [(dynamics B).self,(dynamics B).self,tensor_map,tensor_map] at h
  exact h

theorem minor_derivative (a : ℝ) (hfg : Reciprocal f g) (hf : f ≠ 0) (hx : x ≠ 0) :
    HasDerivAt (fun t => minor f (reject f g) x (reject x (B.C a x))
      ((dynamics B).U a t (tensor f x)))
      ((⟪f,f⟫_ℂ * ⟪x,x⟫_ℂ) *
        (-Complex.I * (⟪reject f g,g⟫_ℂ * ⟪reject x (B.C a x),B.C a x⟫_ℂ))) a := by
  refine (minor_rate (tensor_rate B hfg x a) ((dynamics B).self a (tensor f x))
    (reject_left hf g) (reject_left hx (B.C a x))).congr_deriv ?_
  rw [inner_smul_right,inner_add_right,tensor_inner,tensor_inner,reject_left hf,
    zero_mul,zero_add]

theorem domain_entangled (a : ℝ) (hfg : Reciprocal f g) (hf : f ≠ 0) (hx : x ≠ 0)
    (hC : ∀ z : ℂ, B.C a x ≠ z • x) :
    ∀ᶠ t in 𝓝[≠] a, ¬Product ((dynamics B).U a t (tensor f x)) := by
  have hd := minor_derivative B a hfg hf hx
  have hn := hd.eventually_ne (c := 0)
    (mul_ne_zero (mul_ne_zero (inner_self_ne_zero.mpr hf) (inner_self_ne_zero.mpr hx))
      (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (mul_ne_zero (reject_detect hf (hfg.independent hf)) (reject_detect hx hC))))
  exact hn.mono fun _ ht hp => ht (hp.minor_zero _ _ _ _)

theorem entangled (a : ℝ) (hf : f ≠ 0) (hx : x ≠ 0) (hC : ∀ z : ℂ, B.C a x ≠ z • x) :
    ∀ᶠ t in 𝓝[≠] a, ¬Product ((dynamics B).U a t (tensor f x)) := by
  obtain ⟨F,g,hF,hfg,h⟩ := regularize hf
  filter_upwards [domain_entangled B a hfg hF hx hC] with t ht
  exact fun hp => ht (hp.smul (scale_change B a t x h))

theorem entangled_phase (a : ℝ) (hf : f ≠ 0) (hx : x ≠ 0)
    (hC : ∀ z : ℂ, B.C a x ≠ z • x) :
    ∀ᶠ t in 𝓝[≠] a, ∀ (z : ℝ → ℂ) (Y : Kin E),
      (∀ᵐ k : ℝ ∂volume, ‖z k‖ = 1) →
      (∀ᵐ k : ℝ ∂volume, Y k = z k • ((dynamics B).U a t (tensor f x)) k) →
      ¬Product Y := by
  filter_upwards [entangled B a hf hx hC] with t ht z Y hn hz
  exact fun hp => ht ((product_iff_phase hn hz).mp hp)

def Entangles (x : E) : Prop :=
  ∀ (a : ℝ) {f : Weyl.H}, f ≠ 0 →
    ∀ᶠ t in 𝓝[≠] a, ¬Product ((dynamics B).U a t (tensor f x)) ∧
      ∀ (z : ℝ → ℂ) (Y : Kin E), (∀ᵐ k : ℝ ∂volume, ‖z k‖ = 1) →
        (∀ᵐ k : ℝ ∂volume, Y k = z k • ((dynamics B).U a t (tensor f x)) k) →
        ¬Product Y

theorem entangles_of_nonscalar (hx : x ≠ 0) (hC : ∀ a : ℝ, ∀ z : ℂ, B.C a x ≠ z • x) :
    Entangles B x :=
  fun a _ hf => (entangled B a hf hx (hC a)).and (entangled_phase B a hf hx (hC a))

#print axioms tensor_rate
#print axioms minor_derivative
#print axioms domain_entangled
#print axioms entangled
#print axioms entangled_phase
#print axioms Entangles
#print axioms entangles_of_nonscalar
end ADM.Gowdy.VolumeRotor
