import TorusGravitonControl
import TorusGravitonInputFinite

/-! # Quantitative pair control for every initially empty high mode -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

open AntiWick.Infinite (End)
open Sample (ev ev_eq ev_real Hilbert)
variable {N : ℕ} {x : Hilbert} {y ε : ℝ}

open AntiWick.Infinite (vacuum_unit)
variable {n l : ℕ} {h C D : ℝ} {ψ : ℝ → Hilbert}

open TorusAtlas.Clip.Boundary (particles)
variable {h₀ : ℝ} {X : ℝ → ℝ → Hilbert}

def run (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (x : Hilbert) (h t : ℝ) : Hilbert := clockU (atPlanck β h) ρ w t x

@[simp] theorem run_norm (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (x : Hilbert) (h t : ℝ) : ‖run β ρ w x h t‖ = ‖x‖ :=
  LinearIsometryEquiv.norm_map _ _

@[simp] theorem run_zero (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (x : Hilbert) (h : ℝ) : run β ρ w x h 0 = x := by
  simp only [run,clockU,add_zero]
  exact TorusUnitary.Path.evolve_self _ _ _ _

def Quiet (D : ℝ) (x : Hilbert) : Prop :=
  ∀ i : Site, D < siteFreq i → unitEntry i x.val 0 0 = 1

theorem finite_quiet (hx : x ∈ particles) (hu : ‖x‖ = 1) : ∃ D ≥ (0:ℝ), Quiet D x := by
  obtain ⟨D,hD,h⟩ := finite_empty hx
  exact ⟨D,hD,fun i hi => by rw [h i hi,hu,one_pow,Complex.ofReal_one]⟩

theorem vacuum_quiet : Quiet 0 vacuum := by
  intro i _
  simp [unitEntry,E_vacuum]

theorem control_finite (w : Window u a) (ρ : TorusQuantum.Width)
    (hx : x ∈ particles) (hu : ‖x‖ = 1) :
    ∃ C ≥ (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β → ∀ h : ℝ,
      0 < h → h ≤ ((allowance s)⁻¹)^2 →
      Controlled s c a C h (run β ρ w x h) := by
  obtain ⟨D,hD,he⟩ := finite_growth w ρ hx hu.le
  exact control_on w ρ hu hD he

theorem rapid_on (w : Window u a) (ρ : TorusQuantum.Width)
    (hx : x ∈ particles) (hu : ‖x‖ = 1) (hq : Quiet D x) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 < h → h ≤ ((allowance s)⁻¹)^2 → Budget h n →
      ∀ β : ScaleTT.Frame, Matched s β →
      ∀ i : Site, D < siteFreq i → siteFreq i ≤ 4 * (n:ℝ)^5 →
      ∀ t, |t| ≤ a →
        ‖down i n (run β ρ w x h t) - v (gain s c i) t • run β ρ w x h t‖ ≤ 1 / (n:ℝ)^p := by
  obtain ⟨C,hC,h⟩ := control_finite w ρ hx hu
  obtain ⟨r,hr,hr',hr''⟩ := uniform_radius s u.branch w.pos.le
  filter_upwards [loss_small a C (velocityBound s c a) hr hr' p]
    with n hn l hl hl' he β hm i hi hi' t ht
  have hh := (h β hm l hl hl').residual u.branch hC hl he (fun _ => (run_norm _ _ _ _ _ _).trans hu)
    hi' (hr'' i) hr' ht
  rw [run_zero,hq i hi,sub_self,norm_zero,mul_zero,add_zero] at hh
  exact le_of_sq_le_sq (hh.trans hn) (by positivity)

#print axioms run_norm
#print axioms run_zero
#print axioms finite_quiet
#print axioms vacuum_quiet
#print axioms control_finite
#print axioms rapid_on

end ADM.Quantum.Osgood.Pair
