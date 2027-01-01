import TorusGravitonInputFiniteRate

/-! # Initial and propagated energy bounds beyond the vacuum -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site idx)
open AntiWick.Infinite (AllMode AllOcc Space neutral analyze law)
open AntiWick.Infinite.Occupation (TotalBound ModeBound)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas weaken weakCoord)
open TorusAtlas.Clip (Window Slots data)
open TorusAtlas.Clip.Boundary (particles)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (coefficient envelope envelope_pos site)
open Noise
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 900000
variable {s c a d m B : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {x : ↥neutral} {F : Labels → Slots}

/-- No normalisation or occupation cutoff is needed for the initial estimate.
The same constant works for inputs of bounded norm and uniformly bounded mode means. -/
theorem initial_under_cap (w : Window u a) (ρ : TorusQuantum.Width)
    (M : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ D ≥ (0 : ℝ), ∀ x : ↥neutral, ‖x‖ ≤ M → (∀ i, ModeBound x.val i C) →
      ∀ β : ScaleTT.Frame, Matched s β → β.unit * allowance s ≤ 1 →
        loadEnergy β ρ w x 0 ≤ D * β.hbar ^ ((9:ℝ)/10) := by
  have ha := allowance_positive s
  have hv := vacuumConstant_nonneg s w.pos ρ
  refine ⟨vacuumConstant s a ρ * allowance s ^ ((9:ℝ)/5) * (1 + M^2 + C),by positivity,?_⟩
  intro y hy hm β hb h
  have hp := β.hbar_pos
  refine (initial_of_modes w ρ hC hm hb h).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
  exact add_le_add_right (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) _) _

theorem finite_initial (w : Window u a) (ρ : TorusQuantum.Width) (hx : x ∈ particles) :
    ∃ D ≥ (0 : ℝ), ∀ β : ScaleTT.Frame, Matched s β → β.unit * allowance s ≤ 1 →
      loadEnergy β ρ w x 0 ≤ D * β.hbar ^ ((9:ℝ)/10) := by
  obtain ⟨C,hC,hm⟩ := finite_totalBound hx
  obtain ⟨D,hD,h⟩ := initial_under_cap w ρ ‖x‖ hC
  exact ⟨D,hD,h x le_rfl hm.mode⟩

theorem finite_growth (w : Window u a) (ρ : TorusQuantum.Width) (hx : x ∈ particles)
    (hu : ‖x‖ ≤ 1) :
    ∃ D ≥ (0 : ℝ), ∀ β : ScaleTT.Frame, Matched s β → β.unit * allowance s ≤ 1 →
      ∀ t : ℝ, |t| ≤ a → loadEnergy β ρ w x t ≤ D * β.hbar ^ ((9:ℝ)/10) := by
  obtain ⟨C,hC,g⟩ := Pair.energy_growth w ρ
  obtain ⟨D,hD,h⟩ := finite_initial w ρ hx
  refine ⟨C * D,mul_nonneg hC.le hD,?_⟩
  intro β hm hb t ht
  rw [mul_assoc]
  exact (g β hm x hu t ht).trans (mul_le_mul_of_nonneg_left (h β hm hb) hC.le)

#print axioms finite_unused
#print axioms finite_table
#print axioms finite_empty
#print axioms initial_of_modes
#print axioms initial_under_cap
#print axioms finite_initial
#print axioms finite_growth

end ADM.Quantum.Osgood.Pair
