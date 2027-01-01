import GowdyVolumeUVPositiveBase

/-! # A strict reversal with positive initial mass

The time endpoints, threshold, rate and band are unchanged. The
original envelope may be perturbed within any prescribed neighborhood.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set MeasureTheory
open ArealFourier (fourier tensor tensor_norm)
open VolumeUVCdf (cdf cdf_top cdf_shift cdf_joint)
open VolumeFlow (left)
open scoped Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

variable {U : ℝ → ℝ → Product.Op State} {l u A B c v : ℝ}
variable {g : Weyl.H}

private theorem open_gain {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (y : E) (V : Product.Op (History.Kin E)) (c r : ℝ) :
    IsOpen {f : Weyl.H | cdf (tensor f y) c + r < cdf (V (tensor f y)) c} := by
  have hc : Continuous (fun _ : Weyl.H => c) := continuous_const
  have hc' : Continuous (fun _ : Weyl.H => r) := continuous_const
  have hi := (cdf_joint (E := E)).comp ((ArealFourier.tensor_continuous y).prodMk hc)
  have hf := (cdf_joint (E := E)).comp ((V.continuous.comp (ArealFourier.tensor_continuous y)).prodMk hc)
  exact isOpen_lt (hi.add hc') hf

theorem positive_step (hlu : l < u) (V : Product.Op State) (c r : ℝ)
    (hg : ‖g‖ = 1) (hs : ∀ᵐ k : ℝ, k ∉ Icc l u → g k = 0)
    (h : cdf (tensor g Ω) c + r < cdf (V (tensor g Ω)) c)
    {O : Set Weyl.H} (ho : O ∈ 𝓝 g) :
    ∃ f : Weyl.H, ‖f‖ = 1 ∧ (∀ᵐ k : ℝ, k ∉ Icc l u → f k = 0) ∧
      0 < cdf (tensor f Ω) c ∧ cdf (tensor f Ω) c + r < cdf (V (tensor f Ω)) c ∧
      f ∈ O := by
  obtain ⟨f,h1,h2,h3,h4,h5⟩ := positive_near hlu c hg hs
    (inter_mem ((open_gain Ω V c r).mem_nhds h) ho)
  exact ⟨f,h1,h2,h3,h4,h5⟩

theorem Reverses.positive (h : Reverses U l u A B c v) (hlu : l < u) :
    ∃ a b : ℝ, A ≤ a ∧ a < b ∧ b < B ∧ ∃ g : Weyl.H, ‖g‖ = 1 ∧
      (∀ᵐ k : ℝ, k ∉ Icc l u → g k = 0) ∧ 0 < cdf (tensor g Ω) c ∧
      cdf (tensor g Ω) c + v*(b-a) < cdf (U a b (tensor g Ω)) c := by
  obtain ⟨a,b,ha,hab,hb,f,hf,hs,hr⟩ := h
  obtain ⟨y,hy,hys,hp,hy',_⟩ :=
    positive_step hlu (U a b) c (v*(b-a)) hf hs hr (O := univ) univ_mem
  exact ⟨a,b,ha,hab,hb,y,hy,hys,hp,hy'⟩

#print axioms positive_step
#print axioms Reverses.positive

end ADM.Gowdy.VolumeUV
