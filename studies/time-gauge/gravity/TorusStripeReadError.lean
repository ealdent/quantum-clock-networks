import TorusStripeReadMove

/-! # Root-mean-square error of the evolving reading on a single state -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode embed neutral)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusQuantum (Mode)
open Clip (Window)
variable {s a H p : ℝ} {u : Atlas s (-4*H)} {d : State}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site}
open Osgood
open AntiWick (Invariant turn)
open AntiWick.Infinite.Packet.Chart (canonical)
open AntiWick.Infinite
variable {α : Labels} {D : Detector} {P : Probe (Mode S)}
  {f : Labels → ℝ} {g : (Mode S → ℂ) → ℝ} {r : ℝ}

variable {ψ : Preparation}

theorem packet_unitary (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ψ : Preparation) (h t : ℝ) :
    let b := atPlanck β h
    (clock_regular b ρ w).path.U b.hbar⁻¹ 0 t (ψ h) = packetState β ρ w ψ h t := by
  rw [packetState]
  dsimp only
  rw [← TorusUnitary.Path.evolve_apply,clock_flow]
  rfl

/-- The square root of the spectral second moment around tL, including the bias. -/
def error (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ψ : Preparation) (D : Detector) (L h t : ℝ) :=
  ‖quantized β D h (packetState β ρ w ψ h t) -
    ((t*L:ℝ):ℂ) • packetState β ρ w ψ h t‖

theorem error_at_start (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ψ : Preparation) (D : Detector) (L h : ℝ) :
    error β ρ w ψ D L h 0 = ‖quantized β D h (ψ h)‖ := by
  simp only [error,packet_start,zero_mul,Complex.ofReal_zero,zero_smul,sub_zero]

theorem error_bound (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ψ : Preparation) (D : Detector) (L h : ℝ) {δ ε : ℝ} (hδ : 0 < δ)
    (hb : ∀ t ∈ Set.Icc (-δ) δ, ‖heisenbergOp β ρ w D h t (packetState β ρ w ψ h t) -
      (L:ℂ) • packetState β ρ w ψ h t‖ ≤ ε) {t : ℝ} (ht : t ∈ Set.Icc (-δ) δ) :
    error β ρ w ψ D L h t ≤ ‖quantized β D h (ψ h)‖ + ε * |t| := by
  let b := atPlanck β h
  let A := (clock_regular b ρ w).path
  have e : ∀ y, A.U b.hbar⁻¹ 0 y (ψ h) = packetState β ρ w ψ h y :=
    packet_unitary β ρ w ψ h
  unfold error
  rw [← e t]
  apply Motion.motion A (quantized β D h) (ψ h) b.hbar L hδ _ ht
  intro y hy
  rw [e y]
  exact hb y hy

theorem joint_sensor (w : Window u a) (h : Fits a s H p) (hp : SmallWave p)
    (hS : stripeSites ⊆ S) (hl : Localized (center β ρ s H p) ψ) :
    Tendsto (fun y : ℝ × ℝ =>
      ‖heisenbergOp β ρ w (sensor β ρ w S) y.1 y.2 (packetState β ρ w ψ y.1 y.2) -
        (calibration s H p : ℂ) • packetState β ρ w ψ y.1 y.2‖)
      launchFilter (𝓝 0) := by
  obtain ⟨A,hA,hc,he,hL⟩ := sensor_lift β ρ w S
  have hv := joint_bracket β ρ w hl hA hL
  rw [cylinder_bracket β ρ w _ _ hc hA,he,initial_rate β ρ w h hp hS] at hv
  exact hv

theorem error_window (w : Window u a) (h : Fits a s H p) (hp : SmallWave p)
    (hS : stripeSites ⊆ S) (hl : Localized (center β ρ s H p) ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < a ∧ ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc (-δ) δ,
      error β ρ w ψ (sensor β ρ w S) (calibration s H p) l t ≤
        ‖quantized β (sensor β ρ w S) l (ψ l)‖ + ε * |t| := by
  obtain ⟨δ,hδ,hδ',hb⟩ := joint_open (P:=fun l t =>
    ‖heisenbergOp β ρ w (sensor β ρ w S) l t (packetState β ρ w ψ l t) -
      (calibration s H p : ℂ) • packetState β ρ w ψ l t‖ < ε)
    ((joint_sensor w h hp hS hl).eventually (gt_mem_nhds hε)) w.pos
  refine ⟨δ,hδ,hδ',?_⟩
  filter_upwards [hb] with l hl' t ht
  exact error_bound β ρ w ψ _ _ l hδ (fun y hy => (hl' y hy).le) ht

#print axioms error_bound
#print axioms error_window

end ADM.Quantum.TorusAtlas.Stripe
