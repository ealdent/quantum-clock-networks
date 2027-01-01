import TorusCanonicalRadiationUniform

/-! # Carrier approximation in the free physical motion -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open AntiWick.Infinite (neutral End)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve dynamics_law)
open ADM.Slice.WaveSharp (phase phase_norm phase_add)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000
variable {E : Fock.Lift.Scheme} {K K' : Set Fock.Space} {ε C : ℝ}

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
  {B : T → Fock.Space →L[ℂ] Fock.Space}

/-- Uniform in compact input and calibration sets and all log times in a
bounded interval. The reserve and finite-label thresholds are independent. -/
theorem radiation_family (s c a : ℝ) (J : Reserve E)
    (hb : ∀ i, ‖B i‖ ≤ C) (hc : ∀ x, Continuous (fun i => B i x))
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ rl : ℕ × Finset (Multiset WaveMode) in atTop, ∀ x ∈ K, ∀ t, |t| ≤ a →
      ∀ i, ‖observe (light s c t) (carrierOp J rl.1 rl.2 (B i)).val (J.physical rl.1 x) -
          J.physical rl.1 (radiation s c t (B i) x)‖ < ε := by
  let M := |(-4/c)*Real.exp (-s)| * (1 + Real.exp a)
  filter_upwards [radiate_family M J hb hc hK he] with rl hrl x hx t ht i
  exact hrl x hx _ (elapsed_bound s c ht) _ (light_physical s c t J rl.1) i

/-- Independent variable endpoints, with the intervening conformal time. -/
theorem radiation_beam_family (s c a : ℝ) (J : Reserve E)
    (hb : ∀ i, ‖B i‖ ≤ C) (hc : ∀ x, Continuous (fun i => B i x))
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ rl : ℕ × Finset (Multiset WaveMode) in atTop, ∀ x ∈ K,
      ∀ p q, |p| ≤ a → |q| ≤ a → ∀ i,
        ‖observe (beam s c p q) (carrierOp J rl.1 rl.2 (B i)).val (J.physical rl.1 x) -
          J.physical rl.1 (radiate (elapsed s c q - elapsed s c p) (B i) x)‖ < ε := by
  let M := |(-4/c)*Real.exp (-s)| * (1 + Real.exp a)
  filter_upwards [radiate_family (M+M) J hb hc hK he] with rl hrl x hx p q hp hq i
  have hr := (abs_sub (elapsed s c q) (elapsed s c p)).trans
    (add_le_add (elapsed_bound s c hq) (elapsed_bound s c hp))
  exact hrl x hx _ hr _ (beam_physical s c p q J rl.1) i

theorem radiation_limit (s c a : ℝ) (J : Reserve E)
    (B : Fock.Space →L[ℂ] Fock.Space) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ rl : ℕ × Finset (Multiset WaveMode) in atTop, ∀ x ∈ K, ∀ t, |t| ≤ a →
      ‖observe (light s c t) (carrierOp J rl.1 rl.2 B).val (J.physical rl.1 x) -
        J.physical rl.1 (radiation s c t B x)‖ < ε := by
  filter_upwards [radiation_family s c a J (B := fun _ : Unit => B)
    (C := ‖B‖) (fun _ => le_rfl) (fun _ => continuous_const) hK he] with rl hrl x hx t ht
  exact hrl x hx t ht ()

theorem radiation_beam_limit (s c a : ℝ) (J : Reserve E)
    (B : Fock.Space →L[ℂ] Fock.Space) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ rl : ℕ × Finset (Multiset WaveMode) in atTop, ∀ x ∈ K,
      ∀ p q, |p| ≤ a → |q| ≤ a →
        ‖observe (beam s c p q) (carrierOp J rl.1 rl.2 B).val (J.physical rl.1 x) -
          J.physical rl.1 (radiate (elapsed s c q - elapsed s c p) B x)‖ < ε := by
  filter_upwards [radiation_beam_family s c a J (B := fun _ : Unit => B)
    (C := ‖B‖) (fun _ => le_rfl) (fun _ => continuous_const) hK he] with rl hrl x hx p q hp hq
  exact hrl x hx p q hp hq ()

#print axioms radiation_family
#print axioms radiation_limit
#print axioms radiation_beam_family
#print axioms radiation_beam_limit

end ADM.Quantum.Osgood.Quadratic.Canonical
