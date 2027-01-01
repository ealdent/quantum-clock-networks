import GowdyVolumeUVZeno
import GowdyVolumeUVCdf

/-! # The compressed inputs are vacuum launches on the original support -/

noncomputable section
namespace ADM.Gowdy.VolumeUVGain
open History MeasureTheory Filter VolumeFlow VolumeUVZeno
open ArealFourier (fourier tensor tensor_ae tensor_norm)
open VolumeUVCdf (cdf)
open scoped InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {U : ℝ → ℝ → Product.Op (Kin E)} {Ω : E}
variable {m n : ℕ} {f : Weyl.H} {x : Kin E} {S : Set ℝ} {c v : ℝ}

def envelope (Ω : E) (x : Kin E) : Weyl.H := (innerSL ℂ Ω).compLp x

theorem envelope_ae (Ω : E) (x : Kin E) :
    ∀ᵐ k : ℝ, envelope Ω x k = ⟪Ω,x k⟫_ℂ :=
  (innerSL ℂ Ω).coeFn_compLp' x

theorem P_eq_tensor (Ω : E) (x : Kin E) :
    P Ω x = tensor (envelope Ω x) Ω := by
  apply Lp.ext
  filter_upwards [P_ae Ω x, tensor_ae (envelope Ω x) Ω, envelope_ae Ω x] with k hp ht he
  rw [hp, ht, he]

theorem P_tensor (hΩ : ‖Ω‖ = 1) (f : Weyl.H) :
    P Ω (tensor f Ω) = tensor f Ω := by
  apply Lp.ext
  filter_upwards [P_ae Ω (tensor f Ω), tensor_ae f Ω] with k hp ht
  rw [hp, ht, project_inner hΩ]

theorem P_iff_tensor (hΩ : ‖Ω‖ = 1) :
    P Ω x = x ↔ ∃ g : Weyl.H, x = tensor g Ω := by
  constructor
  · intro hp
    exact ⟨envelope Ω x, hp.symm.trans (P_eq_tensor Ω x)⟩
  rintro ⟨g,rfl⟩
  exact P_tensor hΩ g

theorem envelope_unit (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (hp : P Ω x = x) :
    ‖envelope Ω x‖ = 1 := by
  have he := congrArg norm ((P_eq_tensor Ω x).symm.trans hp)
  rwa [tensor_norm, hΩ, mul_one, hx] at he

theorem envelope_support (Ω : E) (hx : ∀ᵐ k : ℝ, k ∉ S → x k = 0) :
    ∀ᵐ k : ℝ, k ∉ S → envelope Ω x k = 0 := by
  filter_upwards [hx, envelope_ae Ω x] with k hk he
  intro hs
  rw [he, hk hs, inner_zero_right]

theorem compressed_input (hΩ : ‖Ω‖ = 1) (hloc : Locality U)
    (hf : ∀ᵐ k : ℝ, k ∉ S → f k = 0) (hunit : ‖f‖ = 1) (m j : ℕ) :
    ‖compressed U Ω m j (tensor f Ω)‖ ≤ 1 ∧
    P Ω (compressed U Ω m j (tensor f Ω)) = compressed U Ω m j (tensor f Ω) ∧
    (∀ᵐ k : ℝ, k ∉ S → compressed U Ω m j (tensor f Ω) k = 0) := by
  have hn := compressed_norm_ae hΩ hloc.norm_ae m j (tensor f Ω)
  have he : ‖tensor f Ω‖ = 1 := by rw [tensor_norm, hunit, hΩ, mul_one]
  refine ⟨(Lp.norm_le_norm_of_ae_le hn).trans_eq he, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [P_ae Ω (compressed U Ω m j (tensor f Ω)),
      compressed_vacuum hΩ U m j f] with k hp hv
    exact hp.trans hv.symm
  filter_upwards [hf, hn, tensor_ae f Ω] with k hk hb ht
  intro hs
  rw [ht, hk hs, zero_smul, norm_zero, norm_le_zero_iff] at hb
  exact hb

#print axioms envelope
#print axioms envelope_ae
#print axioms P_eq_tensor
#print axioms P_tensor
#print axioms P_iff_tensor
#print axioms envelope_unit
#print axioms envelope_support
#print axioms compressed_input

end ADM.Gowdy.VolumeUVGain
