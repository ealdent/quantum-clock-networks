import TorusQuadraticFactor
import TorusQuadraticLettersBase

/-! # Spectator independence on the neutral subspace. -/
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

/-- The same Hamiltonian on the ambient Fock space, before the neutral restriction. -/
def ambient {F : ℝ → Detector} (r : TimeContinuous F) : Path Space where
  H t := (F t).op
  hermitian t := (F t).symmetric
  continuous := by
    refine continuous_iff_continuousAt.mpr fun t => Metric.tendsto_nhds.mpr ?_
    intro ε he
    filter_upwards [r t (ε / 2) (half_pos he)] with s hs
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (AntiWick.Infinite.operator_distance
      _ (F s).measurable (F s).bounded _ (F t).measurable (F t).bounded
      (fun z => (hs z).le)) (half_lt_self he)

theorem ambient_eq {F : ℝ → Detector} (r : TimeContinuous F)
    (κ s t : ℝ) (x : ↥neutral) :
    (r.path.evolve κ s t x).val = (ambient r).evolve κ s t x.val :=
  Path.map_evolve (A := r.path) (D := ambient r) neutral.subtypeL (fun _ _ => rfl) _ _ _ x

theorem active_supported (p q : ℝ) :
    Supported A ((active_regular β ρ w A 0).path.U β.hbar⁻¹ p q) := by
  refine ⟨(ambient (active_regular β ρ w A 0)).U β.hbar⁻¹ p q,
    ambient_eq (active_regular β ρ w A 0) _ _ _, ?_⟩
  rintro (g|⟨i,b⟩) hi n m <;> apply Path.commutes_U <;> intro t
  · exact active_shear_E β ρ w A 0 t g n m
  · exact active_E β ρ w 0 t (fun h => hi i h b rfl) b n m

theorem pass {P : End} (hp : Supported A P) (t : ℝ) (x : ↥neutral) :
    restU β ρ w A t (P x) = P (restU β ρ w A t x) := by
  apply Path.pass_evolve (A := (bystander_regular β ρ w A).path) (K := P)
  intro r
  obtain ⟨B,hB,h⟩ := hp
  have he := bystander_commute β ρ w A r (B := B)
    (fun g => h (.inl g) (by simp))
    (fun i hi b => h (.inr (i,b)) (by
      intro j hj k he
      have hij : i = j := (Prod.mk.inj (Sum.inr.inj he)).1
      exact hi (hij ▸ hj)))
  refine ContinuousLinearMap.ext fun y => Subtype.ext ?_
  change (bystander β ρ w A r).op (P y).val = (P ((bystander β ρ w A r).act y)).val
  rw [hB,hB]
  exact congrArg (fun M : Space →L[ℂ] Space => M y.val) he.eq
#print axioms ambient_eq
#print axioms active_supported
#print axioms pass

end ADM.Quantum.Osgood.Quadratic
