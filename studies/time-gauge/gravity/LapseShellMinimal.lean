import LapseShellMetric
import LapseShellLine

/-! # Two and three fixed smooth lapse obstructions on T³ -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open TorusSpace Quantum Quantum.LocalHessian
open Quantum.LatticeTT (mean_product d_sine d_cosine phase_quarter)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
namespace Torus
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {u : Study R (State μ F)} {v : Ω → Volume} {m : Ω → Flux}

namespace Face
variable {d : ℕ} {f : Face d}

theorem lower (hx : u.ψ.val ≠ 0) (h : Probe f u v) (hp : ∀ z, (v z).Positive)
    (ha : ∀ z, 0 < (v z).A f.primary)
    {a : ℕ} (hd : 0 < d) (he : 2 ≤ d + a) (hf : (f.pulses.table u).Mass a)
    {κ : ℝ} (hκ : κ ≠ 0) (hs : Probe.Law f u v κ)
    (hl : f.pulses.Local u) (C : ℝ) :
    ∃ᶠ k in cofinite, ∃ i, C * height k^(d+a-1) < f.pulses.combined u k i := by
  obtain ⟨R₀,hR⟩ := h.bounded hp
  obtain ⟨b,hb,hb'⟩ := h.contact hx hκ ha hs
  exact f.pulses.necessary u hd he hl hR hf hb hb' C

theorem obstruction (hx : u.ψ.val ≠ 0) (h : Probe f u v) (hp : ∀ z, (v z).Positive)
    (ha : ∀ z, 0 < (v z).A f.primary)
    {a : ℕ} (hd : 0 < d) (he : d+a=2) (hf : (f.pulses.table u).Mass a)
    {κ : ℝ} (hκ : κ ≠ 0) (hs : Probe.Law f u v κ)
    (hl : f.pulses.Local u) (hw : Moment u.ψ.val v m)
    {β : ℝ} (hh : f.Bracket u v m β) : False := by
  obtain ⟨R₀,hR⟩ := h.bounded hp
  obtain ⟨b,hb,hb'⟩ := h.contact hx hκ ha hs
  obtain ⟨C,hC⟩ := spatial_le hh hw
  exact f.pulses.no_fixed u hd he.ge hl hR hf hb hb' (C:=C) (by rw [he]; exact hC)

/-- Three lapses L, M₀, M₁ on a plane. Spatial volume needs no derivative. -/
theorem three (hx : u.ψ.val ≠ 0) (h : Probe plane u v) (hp : ∀ z, (v z).Positive)
    (ha : ∀ z, 0 < (v z).A plane.primary)
    (hv : Integrable (fun z => (v z).bound^2 * ρ u.ψ.val z) μ)
    {κ : ℝ} (hκ : κ ≠ 0) (hs : Probe.Law plane u v κ)
    (hl : plane.pulses.Local u) (hw : Moment u.ψ.val v m)
    {β : ℝ} (hh : plane.Bracket u v m β) : False :=
  obstruction hx h hp ha (by decide) (by decide) (h.mass_zero hv) hκ hs hl hw hh

/-- Any mass estimate at the H^(1/2) threshold along the single tested
Fourier ray suffices. There is no hypothesis on transverse frequencies. -/
theorem two (hx : u.ψ.val ≠ 0) (h : Probe line u v) (hp : ∀ z, (v z).Positive)
    (ha : ∀ z, 0 < (v z).A line.primary)
    (hf : (line.pulses.table u).Mass 1)
    {κ : ℝ} (hκ : κ ≠ 0) (hs : Probe.Law line u v κ)
    (hl : line.pulses.Local u) (hw : Moment u.ψ.val v m)
    {β : ℝ} (hh : line.Bracket u v m β) : False :=
  obstruction hx h hp ha (by decide) (by decide) hf hκ hs hl hw hh

open Wheeler
variable {κ β : ℝ}

theorem three_ADM (σ : Ω → Q) (hx : u.ψ.val ≠ 0)
    (h : Probe plane u (Smooth.vol ∘ σ))
    (hv : Integrable (fun z => Motion.L (g (σ z)).v ^ 2 * ρ u.ψ.val z) μ)
    (hκ : κ ≠ 0) (hs : Probe.Law plane u (Smooth.vol ∘ σ) κ)
    (hl : plane.pulses.Local u)
    (hw : Moment u.ψ.val (Smooth.vol ∘ σ) (Smooth.weight ∘ σ))
    (hh : plane.Bracket u (Smooth.vol ∘ σ) (Smooth.weight ∘ σ) β) : False :=
  three hx h (fun z => Smooth.vol_positive (σ z)) (fun z => plane.primary_ADM (σ z)) hv hκ hs hl hw hh

theorem two_ADM (σ : Ω → Q) (hx : u.ψ.val ≠ 0)
    (h : Probe line u (Smooth.vol ∘ σ))
    (hv : Integrable (fun z => (firstJet (σ z)).bound ^ 2 * ρ u.ψ.val z) μ)
    (hκ : κ ≠ 0) (hs : Probe.Law line u (Smooth.vol ∘ σ) κ)
    (hl : line.pulses.Local u)
    (hw : Moment u.ψ.val (Smooth.vol ∘ σ) (Smooth.weight ∘ σ))
    (hh : line.Bracket u (Smooth.vol ∘ σ) (Smooth.weight ∘ σ) β) : False :=
  two hx h (fun z => Smooth.vol_positive (σ z)) (fun z => line.primary_ADM (σ z))
    (along_mass h (v':=firstJet ∘ σ) (fun z => along_ADM (σ z)) hv) hκ hs hl hw hh

end Face
end Torus
#print axioms Torus.Face.lower
#print axioms Torus.Face.three
#print axioms Torus.Face.two
#print axioms Torus.Face.three_ADM
#print axioms Torus.Face.two_ADM
end ADM.LapseShell
