import TorusParityPull

/-! # Moving the local parity through the positive integral quantization -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveParity
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short WaveRead AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open MeasureTheory AntiWick.Infinite
open AntiWick (turn character)
open scoped ENNReal

theorem flip_cont (k : Site) : Continuous (flip k) :=
  continuous_pi fun i => continuous_const.mul (continuous_apply i)

theorem flip_inv (k : Site) {f : Labels → ℝ} {w : AllMode → ℝ} (h : Invariant w f) :
    Invariant w (f ∘ flip k) := by
  intro t y
  have he : flip k (turn w t y) = turn w t (flip k y) := by
    funext i
    exact mul_left_comm _ _ _
  rw [Function.comp_apply,he,h t,Function.comp_apply]

theorem flip_scale (k : Site) (d : ℝ) (y : Labels) : flip k (d • y) = d • flip k y := by
  funext i
  simp only [Pi.smul_apply,flip,turn,mul_smul_comm]

theorem transport (k : Site) (x : ↥neutral) (f : Labels → ℝ) (hf : Measurable f)
    {C : ℝ} (hb : ∀ y, |f y| ≤ C) :
    ⟪(parity k x).val,AntiWick.Infinite.operator f hf hb (parity k x).val⟫_ℂ =
      ⟪x.val,AntiWick.Infinite.operator (f ∘ flip k) (hf.comp (flip_cont k).measurable)
        (fun y => hb (flip k y)) x.val⟫_ℂ := by
  rw [AntiWick.Infinite.diagonal,AntiWick.Infinite.diagonal]
  have ht := law_integral_turn (mark k) Real.pi
    (fun y => (↑(f (flip k y) * ‖analyze AllMode x.val y‖^2) : ℂ))
  simp only [integral_complex_ofReal,Complex.ofReal_inj] at ht
  apply congrArg Complex.ofReal
  change _ = ∫ y, f (flip k y) * ‖analyze AllMode x.val y‖^2 ∂law AllMode
  rw [← ht]
  apply integral_congr_ae
  filter_upwards [flip_ae k x] with y hy
  change _ = f (flip k (flip k y)) * ‖analyze AllMode x.val (flip k y)‖^2
  rw [flip_twice,hy,Function.comp_apply]

#print axioms flip_inv
#print axioms transport

end ADM.Quantum.TorusAtlas.Clip.WaveParity
