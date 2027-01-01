import SliceDirection

/-! # Smooth fields depending on the first spatial jet of an embedding -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {f : Frame} {S : Finset X} {N M : X → ℝ} {B C : X → X}
variable {Y Z : ℝ → Surface} {x : X} {p : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth jointly in the label and immersion jet, over a label neighborhood
of each probe point. No smoothness away from this region is required. -/
def JetRegular (f : Frame) (S : Finset X) (Φ : X × Jet → E) : Prop :=
  ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ∀ z ∈ f.dom, ContDiffAt ℝ ∞ Φ (y,z)

/-- The derivative of a smooth first-jet expression on an arbitrary plot.
In particular the last argument contains the *spatial derivative* of the
plot's velocity. -/
theorem jet_field_deriv {Φ : X × Jet → E}
    (hy : ContDiffAt ℝ ∞ (Function.uncurry Y) (p,x))
    (hΦ : ContDiffAt ℝ ∞ Φ (x, jet (Y p) x)) :
    HasDerivAt (fun r => Φ (x, jet (Y r) x))
      (fderiv ℝ Φ (x, jet (Y p) x) (0,jet (fun y => deriv (fun r => Y r y) p) x)) p :=
  (hΦ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p
    ((hasDerivAt_const p x).prodMk (jet_deriv hy))

variable {Φ : X × Jet → V}

theorem Plot.jet_field {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Y : P → Surface} {p : P} (hy : Plot S Y p) (hg : Good f S (Y p))
    (hΦ : JetRegular f S Φ) : Plot S (fun r x => Φ (x, jet (Y r) x)) p := by
  intro x hx
  have ht : Tendsto Prod.snd (𝓝 (p,x)) (𝓝 x) := continuousAt_snd
  filter_upwards [hy x hx, hy.admissible hg hx, ht.eventually (hΦ x hx)] with r hr hd hf
  have hj : ContDiffAt ℝ ∞ (fun w : P × X => jet (Y w.1) w.2) r :=
    hr.prodMk (smooth_fderiv hr)
  exact (hf _ hd).comp r (contDiffAt_snd.prodMk hj)

theorem SameVelocity.jet_field (hv : SameVelocity S Y Z) (hy : Plot S Y 0) (hz : Plot S Z 0)
    (he : Y 0 = Z 0) (hg : Good f S (Y 0)) (hΦ : JetRegular f S Φ) :
    SameVelocity S (fun r x => Φ (x, jet (Y r) x)) (fun r x => Φ (x, jet (Z r) x)) := by
  intro x hx
  have heq : ∀ᶠ y in 𝓝 x, (fun u => deriv (fun r => Y r u) 0) =ᶠ[𝓝 y]
      (fun u => deriv (fun r => Z r u) 0) :=
    eventually_eventually_nhds.mpr (hv x hx)
  filter_upwards [hy.along hx, hz.along hx, hg x hx, hΦ x hx, heq] with y hY hZ hd hf hvel
  have hj : jet (fun u => deriv (fun r => Y r u) 0) y =
      jet (fun u => deriv (fun r => Z r u) 0) y :=
    Prod.ext hvel.self_of_nhds hvel.fderiv_eq
  have h₁ := hf _ hd.2
  have h₂ : ContDiffAt ℝ ∞ Φ (y, jet (Z 0) y) := he ▸ h₁
  change deriv (fun r => Φ (y, jet (Y r) y)) 0 = deriv (fun r => Φ (y, jet (Z r) y)) 0
  rw [(jet_field_deriv hY h₁).deriv, (jet_field_deriv hZ h₂).deriv, he, hj]

theorem Direction.of_jet (f : Frame) (hΦ : JetRegular f S Φ) :
    Direction f S (fun A x => Φ (x, jet A x)) where
  smooth hy hg := hy.jet_field hg hΦ
  first hy hz he hg hv := hv.jet_field hy hz he hg hΦ

/-- The lapse and shift may both depend on the current immersion jet. -/
theorem Direction.deform_jet (f : Frame) {a : X × Jet → ℝ} {b : X × Jet → X}
    (ha : JetRegular f S a) (hb : JetRegular f S b) :
    Direction f S (fun A => ADM.Slice.deform f (fun x => a (x, jet A x))
      (fun x => b (x, jet A x)) A) := by
  apply Direction.of_jet f (Φ := fun w => a w • f.n w.2 + w.2.2 (b w))
  intro x hx
  filter_upwards [ha x hx, hb x hx] with y h₁ h₂
  intro z hz
  exact ((h₁ z hz).smul ((f.smoothAt hz).comp (y,z) contDiffAt_snd)).add
    (contDiffAt_snd.snd.clm_apply (h₂ z hz))

#print axioms jet_field_deriv
#print axioms Direction.of_jet
#print axioms Direction.deform_jet
end ADM.Slice
