import TorusSectorProductSupport

/-! # Asymptotic multiplicativity of the physical operators -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate Real
open Osgood (Probe)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {K : Set Labels} {ψ : ℝ → ↥neutral}

def Test.toProbe (F : Test) : Probe AllMode :=
  ⟨F.f,F.cont.measurable,F.bounded.choose,F.bounded.choose_spec⟩

def Test.product (F G : Test) : Test where
  f z := F.f z * G.f z
  cont := F.cont.mul G.cont
  bounded := ⟨_,(F.toProbe.product G.toProbe).bounded⟩
  inv j t z := by dsimp only; rw [F.inv j t z,G.inv j t z]

theorem Test.eq_of_values {F G : Test} (he : ∀ z, F.f z = G.f z) : F = G := by
  cases F
  cases G
  congr 1
  exact funext he

theorem Test.product_comm (F G : Test) : F.product G = G.product F :=
  Test.eq_of_values fun z => mul_comm (F.f z) (G.f z)

/-- The right symbol is the only one whose projection error is needed. -/
theorem Test.product_error (F G : Test) {C : ℝ} (hb : ∀ z, |F.f z| ≤ C)
    (h : ℝ) (x : ↥neutral) :
    ‖F.op h (G.op h x) - (F.product G).op h x‖ ≤
      C * ‖(G.toProbe.dilate √h).residual x.val‖ := by
  let P : Probe AllMode := ⟨F.f,F.cont.measurable,C,hb⟩
  have hP : (P.dilate √h).op = (F.toProbe.dilate √h).op := Probe.same (fun _ => rfl)
  have hQ : ((P.dilate √h).product (G.toProbe.dilate √h)).op =
      ((F.product G).toProbe.dilate √h).op := Probe.same (fun _ => rfl)
  have he := Leakage.product_error (P.dilate √h) (G.toProbe.dilate √h) x.val
  rw [hP,hQ] at he
  exact he

/-- The left test may vary arbitrarily with h under one eventual global bound. -/
theorem Supported.product_varying_left (hp : Supported K ψ) (hk : IsCompact K)
    (F : ℝ → Test) (G : Test) {C : ℝ}
    (hb : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, |(F h).f z| ≤ C) :
    Tendsto (fun h => ‖(F h).op h (G.op h (ψ h)) - ((F h).product G).op h (ψ h)‖)
      (𝓝[>] 0) (𝓝 0) := by
  have ht := (hp.residual hk G.toProbe G.cont).const_mul C
  rw [mul_zero] at ht
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hb.mono fun h hh => (F h).product_error G hh h (ψ h)) ht

/-- Multiplication of the actual neutral-space observables on every supported family. -/
theorem Supported.product (hp : Supported K ψ) (hk : IsCompact K) (F G : Test) :
    Tendsto (fun h => ‖F.op h (G.op h (ψ h)) - (F.product G).op h (ψ h)‖)
      (𝓝[>] 0) (𝓝 0) :=
  hp.product_varying_left hk (fun _ => F) G (Eventually.of_forall fun _ => F.bounded.choose_spec)

theorem common_target {u v w : ℝ → ↥neutral}
    (hu : Tendsto (fun h => ‖u h - w h‖) (𝓝[>] 0) (𝓝 0))
    (hv : Tendsto (fun h => ‖v h - w h‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => ‖u h - v h‖) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  simpa only [sub_zero,sub_sub_sub_cancel_right] using
    (tendsto_zero_iff_norm_tendsto_zero.mpr hu).sub (tendsto_zero_iff_norm_tendsto_zero.mpr hv)

/-- The unscaled commutator vanishes on supported families. -/
theorem Supported.commutator (hp : Supported K ψ) (hk : IsCompact K) (F G : Test) :
    Tendsto (fun h => ‖F.op h (G.op h (ψ h)) - G.op h (F.op h (ψ h))‖)
      (𝓝[>] 0) (𝓝 0) := by
  have ht := hp.product hk G F
  rw [G.product_comm F] at ht
  exact common_target (hp.product hk F G) ht

#print axioms Test.product_error
#print axioms Supported.product_varying_left
#print axioms Supported.product
#print axioms Supported.commutator

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
