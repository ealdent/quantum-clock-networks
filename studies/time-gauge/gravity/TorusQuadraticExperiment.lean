import TorusQuadraticPassive

/-! # Uniform comparison on active gravitational measurements. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (AllMode neutral End Space)
open TorusUnitary (Path)
variable {a s c : ℝ} {u : Atlas s c}
  (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (A : Finset Site)

open AntiWick.Infinite.Occupation (ParticleCap)

/-- Uniform in all finite collections of wave pairs, in the supported
contraction, and in both vectors, subject only to a particle bound. -/
theorem experiment {N : ℝ → ℕ}
    (hn : Tendsto (fun h : ℝ => h * budget h (N h) ^ 19) (𝓝[>] 0) (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ b : ScaleTT.Frame, Pair.Matched s b →
      let U := clockU (atPlanck b h) ρ w
      ∀ S : Finset Site, ∀ P : End, Supported S P → ‖P‖ ≤ 1 →
      ∀ x y : ↥neutral, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ParticleCap x.val (N h) → ParticleCap y.val (N h) →
      ∀ t, |t| ≤ a →
      let L := localU (atPlanck b h) ρ w S
      ‖⟪U t x,P (U t y)⟫_ℂ - ⟪L t x,P (L t y)⟫_ℂ‖ < ε ∧
      ‖pull U P t t x - y‖ < ‖pull L P t t x - y‖ + ε := by
  filter_upwards [all_particles w ρ hn (half_pos he)] with h hh b hm U S P hp hb x y hx hy nx ny t ht L
  have hl := add_lt_add (hh b hm x hx nx t ht) (hh b hm y hy ny t ht)
  rw [add_halves] at hl
  exact ⟨(passive_error _ ρ w S hp hb hx hy t).trans_lt hl,
    (transfer_finite _ ρ w S hp hb x y t).trans_lt (by rw [add_assoc]; exact add_lt_add_left hl _)⟩

/-- A clock-referred readout. The target must respect the same count
bound. Its extension off the two controlled vectors is unconstrained. -/
theorem active_experiment {N : ℝ → ℕ}
    (hn : Tendsto (fun h : ℝ => h * budget h (N h) ^ 19) (𝓝[>] 0) (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ b : ScaleTT.Frame, Pair.Matched s b →
      let f := atPlanck b h
      ∀ S : Finset Site, ∀ P : End, Supported S P → ‖P‖ ≤ 1 →
      ∀ x : ↥neutral, ‖x‖ ≤ 1 →
      ParticleCap x.val (N h) → ParticleCap (P x).val (N h) →
      ∀ t, |t| ≤ a →
      ‖pull (clockU f ρ w) (adapt f ρ w S t P) t t x - P x‖ < ε := by
  filter_upwards [experiment ρ w hn he] with h hh b hm f S P hp hb x hx nx ny t ht
  have hy : ‖P x‖ ≤ 1 := (P.le_of_opNorm_le hb x).trans (by rwa [one_mul])
  have hl := (hh b hm S _ (adapt_supported f ρ w S hp t)
    (adapt_bound f ρ w S hb t) x (P x) hx hy nx ny t ht).2
  rw [← forget f ρ w S (adapt_supported f ρ w S hp t),exact_adapt f ρ w S hp,
    sub_self,norm_zero,zero_add] at hl
  exact hl
#print axioms experiment
#print axioms active_experiment

end ADM.Quantum.Osgood.Quadratic
