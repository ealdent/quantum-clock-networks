import TorusSymbolAxis

/-! # Non-vacuum readings at the exact particle and frequency caps -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.SymbolTest
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open TorusAtlas (Coord Atlas Ball State)
open LatticeAtlas (envelope coefficient)
open Charge (wave axis_le_wave)
open Cost (weight_sum envelope_pair)
open Chart (canonical)
variable {s c t : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def wing (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : I) (r : ℝ) :=
  canonical b ρ (r • TorusAtlas.wave (axis j) 0) (r • TorusAtlas.wave (axis j) 1)

theorem wing_first (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : I) (r : ℝ) :
    Cost.HasFirst (wing b ρ j r) := by
  refine (Cost.site_sum (α:=wing b ρ j r) ?_).summable
  apply summable_of_ne_finset_zero (s:={axis j})
  intro i hi
  have hn : i ≠ axis j := fun h => hi (Finset.mem_singleton.mpr h)
  rw [wing,Cost.site_formula]
  simp only [Cost.amplitudes,Prod.smul_snd,coefficient_at,hn,false_and,if_false]
  ring

def meter (t : ℝ) (j : I) := observable (test t j)
  (test_continuous t j).measurable (test_bound t j) (test_invariant t j)

theorem wrong_limit (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    {j : I} {r : ℝ} (hr : 0 < r) (hd : Ball s u.t (point s j r)) :
    let α := wing b ρ j r
    ¬ LatticeExact.Vacuum c (u.z (point s j r)) (u.W (point s j r)) ∧
    ∃ ψ : ℝ → ↥neutral, Localized α ψ ∧ (∀ h, ψ h ∈ TorusAtlas.Clip.Boundary.particles) ∧
      (∀ h, ⟪vacuum,ψ h⟫_ℂ = 0) ∧ (∀ᶠ h in 𝓝[>] (0:ℝ), Cost.Caps α h (ψ h)) ∧
      Tendsto (fun h => ‖meter u.t j h (ψ h) - (↑(-(r^2)) : ℂ) • ψ h‖)
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hn : ¬ LatticeExact.Vacuum c (u.z (point s j r)) (u.W (point s j r)) := by
    rw [u.vacuum_iff hd]
    intro he
    have hq := charge_at hd
    rw [he,Pi.zero_apply] at hq
    exact (sq_pos_of_pos hr).ne hq
  have hn' : wing b ρ j r ≠ 0 := by
    intro he
    apply hn
    apply (Chart.balanced_iff b ρ u hd).mp
    change Balanced (wing b ρ j r)
    rw [he]
    intro m
    rw [show paired (0 : Labels) m = 0 from funext fun i => by simp [paired]]
    exact hasSum_zero
  obtain ⟨ψ,hp,hf,hv,hc⟩ := Cost.endpoint (wing_first b ρ j r)
  refine ⟨hn,ψ,hp,hf,hv hn',hc,?_⟩
  have he : test u.t j (wing b ρ j r) = -(r^2) := (test_on_chart b ρ hd j).trans
    (congrArg Neg.neg (charge_at hd))
  rw [← he]
  exact hp.limit _ (test_continuous u.t j).measurable (test_bound u.t j)
    (test_invariant u.t j) (test_continuous u.t j).continuousAt

#print axioms wing_first
#print axioms wrong_limit

end ADM.Quantum.AntiWick.Infinite.Packet.SymbolTest
