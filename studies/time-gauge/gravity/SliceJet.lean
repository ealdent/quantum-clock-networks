import SliceJetBase

/-! # The actual field-dependent hypersurface bracket is a smooth direction -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {f : Frame} {S : Finset X} {N M : X → ℝ} {B C : X → X}
variable {Y Z : ℝ → Surface} {x : X} {p : ℝ}

/-- Shift bracket evaluated on an independent immersion jet. -/
def shiftJet (f : Frame) (N : X → ℝ) (B : X → X) (M : X → ℝ) (C : X → X)
    (r : X × Jet) : X :=
  fderiv ℝ C r.1 (B r.1) - fderiv ℝ B r.1 (C r.1) +
    f.up r.2 (N r.1 • fderiv ℝ M r.1 - M r.1 • fderiv ℝ N r.1)

theorem JetRegular.lapseBracket (f : Frame) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) :
    JetRegular f S (fun r => ADM.Slice.lapseBracket N B M C r.1) := by
  intro x hx
  filter_upwards [hn x hx, hb x hx, hm x hx, hc x hx] with y hy₁ hy₂ hy₃ hy₄
  intro z _
  have hl : ContDiffAt ℝ ∞ (ADM.Slice.lapseBracket N B M C) y :=
    ((hy₃.fderiv_right (m := ∞) (by simp)).clm_apply hy₂).sub
      ((hy₁.fderiv_right (m := ∞) (by simp)).clm_apply hy₄)
  exact hl.comp (y,z) contDiffAt_fst

theorem JetRegular.shiftBracket (f : Frame) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) :
    JetRegular f S (shiftJet f N B M C) := by
  intro x hx
  filter_upwards [hn x hx, hb x hx, hm x hx, hc x hx] with y hy₁ hy₂ hy₃ hy₄
  intro z hz
  have ha : ContDiffAt ℝ ∞ (fun w => fderiv ℝ C w (B w) - fderiv ℝ B w (C w)) y :=
    ((hy₄.fderiv_right (m := ∞) (by simp)).clm_apply hy₂).sub
      ((hy₂.fderiv_right (m := ∞) (by simp)).clm_apply hy₄)
  have hd : ContDiffAt ℝ ∞ (fun w => N w • fderiv ℝ M w - M w • fderiv ℝ N w) y :=
    (hy₁.smul (hy₃.fderiv_right (m := ∞) (by simp))).sub
      (hy₃.smul (hy₁.fderiv_right (m := ∞) (by simp)))
  exact (ha.comp (y,z) contDiffAt_fst).add
    (((f.upAt hz).comp (y,z) contDiffAt_snd).clm_apply (hd.comp (y,z) contDiffAt_fst))

theorem Direction.compose (f : Frame) {S : Finset X} {N M : X → ℝ} {B C : X → X}
    (hn : Regular S ℝ N) (hb : Regular S X B) (hm : Regular S ℝ M) (hc : Regular S X C) :
    Direction f S (ADM.Slice.compose f N B M C) :=
  Direction.deform_jet f (JetRegular.lapseBracket f hn hb hm hc)
    (JetRegular.shiftBracket f hn hb hm hc)

/-- The lapse and shift data are fixed as functions of space. The inverse
spatial metric used to raise the bracket covector varies along the plot. -/
theorem shiftBracket_deriv (hy : ContDiffAt ℝ ∞ (Function.uncurry Y) (p,x))
    (hg : jet (Y p) x ∈ f.dom) (N : X → ℝ) (B : X → X) (M : X → ℝ) (C : X → X) :
    HasDerivAt (fun r => shiftBracket f N B M C (Y r) x)
      (fderiv ℝ f.up (jet (Y p) x) (jet (speed Y p) x)
        (N x • fderiv ℝ M x - M x • fderiv ℝ N x)) p := by
  have hu := ((f.upAt hg).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p (jet_deriv hy)
  have hd := (ContinuousLinearMap.apply ℝ X
    (N x • fderiv ℝ M x - M x • fderiv ℝ N x)).hasFDerivAt.comp_hasDerivAt p hu
  exact hd.const_add (fderiv ℝ C x (B x) - fderiv ℝ B x (C x))

/-- The last summand is the response lost by freezing the shift at Y p. -/
theorem compose_deriv (hy : ContDiffAt ℝ ∞ (Function.uncurry Y) (p,x))
    (hg : jet (Y p) x ∈ f.dom) (N : X → ℝ) (B : X → X) (M : X → ℝ) (C : X → X) :
    HasDerivAt (fun r => compose f N B M C (Y r) x)
      (lapseBracket N B M C x • fderiv ℝ f.n (jet (Y p) x) (jet (speed Y p) x) +
        (fderiv ℝ (speed Y p) x (shiftBracket f N B M C (Y p) x) +
         fderiv ℝ (Y p) x (fderiv ℝ f.up (jet (Y p) x) (jet (speed Y p) x)
           (N x • fderiv ℝ M x - M x • fderiv ℝ N x)))) p := by
  have hj := jet_deriv hy
  have hd := ((f.smoothAt hg).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p hj
  have he : HasDerivAt (fun r => fderiv ℝ (Y r) x) (fderiv ℝ (speed Y p) x) p := hj.snd
  exact (hd.const_smul (lapseBracket N B M C x)).add
    (he.clm_apply (shiftBracket_deriv hy hg N B M C))

#print axioms Direction.compose
#print axioms shiftBracket_deriv
#print axioms compose_deriv
end ADM.Slice
