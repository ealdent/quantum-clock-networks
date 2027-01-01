import TorusPacketCharge
import TorusClipIdentity
import TorusClipPath

/-! # Reading the classical Hamiltonian in the variable-unit physical packet -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


namespace Chart

open TorusAtlas (Coord Atlas Ball)
open TorusAtlas.Clip
variable {s c a r : ℝ} {u : Atlas s c} {x p : Coord} {ψ : ℝ → ↥neutral}

def quantumFrame (b : ScaleTT.Frame) {h : ℝ} (hh : 0 < h) : ScaleTT.Frame :=
  ⟨b.width,b.pos,Real.sqrt h,Real.sqrt_pos.mpr hh⟩

theorem quantum_hbar (b : ScaleTT.Frame) {h : ℝ} (hh : 0 < h) :
    (quantumFrame b hh).hbar = h := Real.sq_sqrt hh.le

variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a)

theorem scaled_symbol (r m : ℝ) (z : Packet.Labels) :
    symbol b ρ ha 1 r (m • z) = symbol b ρ ha m r z := by
  rw [symbol,data,rawQ_scale,rawP_scale]
  rfl

theorem classical (hx : ‖x‖ ≤ a/4) (hp : ‖p‖ ≤ a/4) (r : ℝ) :
    symbol b ρ ha 1 r (canonical b ρ x p) = u.H (r,x,p) := by
  rw [canonical,scaled_symbol,exact_energy b ρ ha hx hp]

theorem scaled_op {h : ℝ} (hh : 0 < h) (hr : |r-s| ≤ a) :
    op (quantumFrame b hh) ρ ha hr =
      observable (symbol b ρ ha 1 r) (symbol_measurable b ρ ha hr 1)
        (global_bound b ρ ha hr 1) (invariant (unitFrame b) ρ ha hr) h := by
  unfold op observable
  congr 1
  funext z
  exact (scaled_symbol b ρ ha r _ z).symm

theorem unit_continuous (hr : |r-s| ≤ a) :
    Continuous (fun z => symbol b ρ ha 1 r z) :=
  (symbol_cont b ρ ha hr).comp (f:=fun z : Packet.Labels => ((1:ℝ),z))
    (continuous_const.prodMk continuous_id)

private theorem from_limit {α : Packet.Labels} (hl : Localized α ψ)
    {f : Packet.Labels → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ z, |f z| ≤ C)
    (hi : ∀ j, Invariant (component j) f) (hc : Continuous f) {v : ℝ} (hv : f α = v)
    (A : ∀ h : ℝ, 0 < h → End)
    (he : ∀ h hh, A h hh = observable f hf hb hi h) :
    ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ hh : 0 < h, ‖A h hh (ψ h) - (v:ℂ) • ψ h‖ < ε := by
  intro ε hε
  filter_upwards [(hl.limit f hf hb hi hc.continuousAt).eventually (gt_mem_nhds hε)] with h hh
  intro hh'
  rw [he,← hv]
  exact hh

theorem reading (hx : ‖x‖ ≤ a/4) (hp : ‖p‖ ≤ a/4)
    (hl : Localized (canonical b ρ x p) ψ) (hr : |r-s| ≤ a) :
    ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ hh : 0 < h,
      ‖energy (quantumFrame b hh) ρ ha r (ψ h) - (u.H (r,x,p) : ℂ) • ψ h‖ < ε := by
  refine from_limit hl (symbol_measurable b ρ ha hr 1)
    (global_bound b ρ ha hr 1) (invariant (unitFrame b) ρ ha hr)
    (unit_continuous b ρ ha hr) (classical b ρ ha hx hp r)
    (fun _ hh => energy (quantumFrame b hh) ρ ha r) ?_
  intro h hh
  exact (energy_eq _ _ _ hr).trans (scaled_op _ _ _ hh hr)

theorem energy_modulus {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ r t : ℝ, |r-s| ≤ a → |t-s| ≤ a → dist r t < δ →
      ∀ (b' : ScaleTT.Frame), ‖energy b' ρ ha r - energy b' ρ ha t‖ ≤ ε := by
  obtain ⟨δ,hd,h⟩ := ha.modulus he
  refine ⟨δ,hd,?_⟩
  intro r t hr ht hrt b'
  rw [energy_eq _ _ _ hr,energy_eq _ _ _ ht]
  apply physical_distance
  intro z
  exact (h _ _ hr ht hrt _ _ (norm_bound ha.pos (rawQ b' ρ b'.unit z))
    (norm_bound ha.pos (rawP b' ρ b'.unit z))).le

#print axioms scaled_op
#print axioms reading
#print axioms energy_modulus

end Chart

end ADM.Quantum.AntiWick.Infinite.Packet
