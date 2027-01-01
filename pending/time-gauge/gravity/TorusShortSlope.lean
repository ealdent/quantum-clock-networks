import TorusShortQuadrature

/-! # The scaled derivative at short separations has a nonzero limit -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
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

variable {s c a : ℝ} {u : Atlas s c}

open TorusRead (balanced balanced_amplitude balanced_unit Ramp window)
variable {A : Family} {α β : Labels} {L K κ : ℝ} {p q : ℝ → ↥neutral}

theorem slope (ha : Stable A s) (hl : Center A s α L) (hk : Center A s β K)
    (hp : Localized α p) (hq : Localized β q) (ho : ∀ h > 0, ⟪p h,q h⟫_ℂ = 0) (κ : ℝ) :
    Tendsto (fun z : ℝ × ℝ => deriv (scan A κ s (quad p q) (plus p q) z.1) z.2)
      zoom (𝓝 (κ * (L-K)/2)) := by
  let x := plus p q
  let y (z : ℝ × ℝ) := propagator A κ s z.1 z.2 (x z.1)
  let yH (z : ℝ × ℝ) := (A z.1).H (s+z.1*z.2) (y z)
  have hu (h : ℝ) (hh : 0 < h) : ‖x h‖ = 1 :=
    balanced_unit (hp.unit h hh) (hq.unit h hh) (ho h hh) norm_one
  have h1 (h : ℝ) (hh : 0 < h) : ⟪p h,x h⟫_ℂ = coeff :=
    balanced_amplitude (hp.unit h hh) (ho h hh) 1
  have h2 (h : ℝ) (hh : 0 < h) : ⟪q h,x h⟫_ℂ = coeff := enter (hq.unit h hh) (ho h hh)
  have hf := combine (p:=p) (q:=q) (y:=y) (L:=1) (K:=1)
    (by simpa only [Complex.ofReal_one,one_mul] using amplitude ha hl hp hu h1 κ)
    (by simpa only [Complex.ofReal_one,one_mul] using amplitude ha hk hq hu h2 κ)
  have hg := combine (p:=p) (q:=q) (y:=yH) (amplitude_H ha hl hp hu h1 κ)
    (amplitude_H ha hk hq hu h2 κ)
  let B (w z : ℂ) := 2 * κ * (w * conj z).im
  have hb : Continuous (fun z : ℂ × ℂ => B z.1 z.2) := by unfold B; fun_prop
  have hm := (hb.tendsto _).comp (hg.prodMk_nhds hf)
  have hpat : B (((L:ℂ) - Complex.I * (K:ℂ))/2) ((((1:ℝ):ℂ) - Complex.I * ((1:ℝ):ℂ))/2) =
      κ * (L-K)/2 := by
    simp [B,Complex.mul_im,Complex.mul_re,Complex.div_ofNat_im,Complex.div_ofNat_re]
    ring
  rw [← hpat]
  refine hm.congr' ?_
  have hh : ∀ᶠ z : ℝ × ℝ in zoom, 0 < z.1 := tendsto_fst.eventually self_mem_nhdsWithin
  filter_upwards [hh] with z hz
  exact (scan_derivative A κ s (quad p q) x hz z.2).deriv.symm

#print axioms slope

end ADM.Quantum.TorusAtlas.Clip.Short
