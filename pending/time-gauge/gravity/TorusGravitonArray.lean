import TorusGravitonArrayRisk

/-! # Uniform readout error for a finite array of compatible meters -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.ArrayMeter
open AntiWick.Infinite (End)
open Sample (Hilbert ev ev_eq Positive raw)
open Finset
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : ι → End} {m : ℕ} {x : Hilbert} {η : ℝ}

variable (hK : ∀ i, IsSelfAdjoint (K i)) (nK : ∀ i, ‖K i‖ ≤ 1)
  (cK : Pairwise (fun i j => Commute (K i) (K j)))

include hK nK cK

theorem failure_range (m : ℕ) (x : Hilbert) (y : ι → ℝ) (η : ℝ) :
    failure K m x y η ∈ Set.Icc 0 (‖x‖^2) := event_range hK nK cK m x _

theorem failure_bound (hm : 0 < m) (hx : ‖x‖ = 1) (y : ι → ℝ) (hη : 0 < η) :
    failure K m x y η ≤
      ((∑ i, ‖K i x - (y i:ℂ) • x‖^2) + Fintype.card ι / (m:ℝ)) / η^2 := by
  rw [← Finset.card_univ]
  refine subset_bound hK nK cK hm hx y hη univ ?_
  intro p hp
  obtain ⟨i,h⟩ := mem_bad.mp hp
  exact ⟨i,mem_univ _,h⟩

/-- Any decoded error event is covered if simultaneous coordinate accuracy excludes it. -/
theorem decoded_bound (hm : 0 < m) (hx : ‖x‖ = 1) (y : ι → ℝ) (hη : 0 < η)
    {S : Finset (Outcome ι m)}
    (hs : ∀ p, (∀ i, |raw m (p i) - y i| < η) → p ∉ S) :
    ev x (event K m S) ≤
      ((∑ i, ‖K i x - (y i:ℂ) • x‖^2) + Fintype.card ι / (m:ℝ)) / η^2 := by
  have sub : S ⊆ bad m y η := by
    intro p hp
    rw [mem_bad]
    by_contra hn
    push_neg at hn
    exact hs p hn hp
  exact (event_mono hK nK cK x sub).trans (failure_bound hK nK cK hm hx y hη)

#print axioms povm
#print axioms marginal
#print axioms prob_marginal
#print axioms event_range
#print axioms loss_eq
#print axioms subset_bound
#print axioms failure_range
#print axioms failure_bound
#print axioms decoded_bound

end ADM.Quantum.Osgood.Pair.ArrayMeter
