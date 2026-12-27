import Formal.ClockIntervenePorts

/-! Keep the preparation channel fixed as well as the observers'
detectors. Even the initial memory marginal can be identical. An
independent pair is supplied through the fresh port on one input. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

open scoped Classical
variable {A M B D K : Type}

theorem seal_marginal [Fintype M] (f : M → K) (ρ : Table (A × M)) :
    left (sealed f ρ) = left ρ := by
  funext x y
  simp [left,sealed]

variable [Fintype M] [Fintype A] [Fintype B] [Fintype D]

theorem bypass {σ : Table A} {μ : Table M} (s : State σ) (u : State μ)
    (f : M → K) (τ : Table B) (V : Send M B D) :
    emit (load (sealed f (tensor σ μ)) (payload τ)) (device V) = tensor σ τ := by
  rw [from_port,seal_marginal,(marginals s u).1]

variable {I : Type} [Fintype I] [Nonempty I] {h : I → ℝ} {E : M → ℝ}

namespace Layout
variable (c : Layout h E)

def realPrefix := tensor (outer (wavePair (I := I))) (right (outer c.start))
def realFresh := payload (outer (wavePair (I := I)))

theorem same_register : State c.realPrefix ∧ State (realFresh (I := I)) ∧
    right c.realPrefix = right (outer c.start) :=
  ⟨tensor_state pair_valid (right_state c.initial),payload_valid pair_valid,
    (marginals pair_valid (right_state c.initial)).2⟩

theorem independent_branch (f : M → K) :
    emit (load (sealed f c.realPrefix) realFresh) (device c.dispenser) = freshSource I :=
  bypass pair_valid (right_state c.initial) f _ _

theorem stationary_branch :
    Invariant (sumLaw (first h) (sumLaw E (freshEnergy (last h))))
      (load (outer c.start) (emptyPort (Duo I))) :=
  (load_stationary c.initial empty_valid).mpr ⟨c.stable,empty_fixed _⟩

omit [Nonempty I] [Fintype M] in
theorem silent {f : M → K} (z : ∀ i j, f (c.f i) = f (c.f j)) :
    sealed f (outer c.start) = outer c.start := by
  funext x y
  by_cases a : x.2 = c.f x.1.1
  · by_cases b : y.2 = c.f y.1.1
    · exact if_pos (by rw [a,b,z])
    simp [sealed,outer,start,b]
  simp [sealed,outer,start,a]

omit [Nonempty I] in
theorem passes_unseen {f : M → K} (z : ∀ i j, f (c.f i) = f (c.f j)) :
    emit (load (sealed f (outer c.start)) (emptyPort (Duo I))) (device c.dispenser) =
      cut (law h) (freshSource I) := by
  rw [c.silent z,from_memory,c.produces]

omit [Nonempty I] in
theorem loses_observed (e : Function.Injective h) {f : M → K} (r : Resolves E f) :
    let σ := emit (load (sealed f (outer c.start)) (emptyPort (Duo I))) (device c.dispenser)
    bright screen σ = mass screen σ :=
  any_size e c.stable r _ _

/-- Same energy law, same fixed channel at both deliveries and same
initial memory marginal, across all choices to write or skip records.
The state of the independent port can differ between the hypotheses. -/
theorem one_machine (e : Function.Injective h) :
    Isometry (device c.dispenser) ∧
    Conserves (sumLaw E (freshEnergy (last h))) (last h)
      (outEnergy c.power E) (device c.dispenser) ∧
    right c.realPrefix = right (outer c.start) ∧
    (∀ f : M → ℝ, emit (load (sealed f c.realPrefix) realFresh)
      (device c.dispenser) = freshSource I) ∧
    emit (load (outer c.start) (emptyPort (Duo I))) (device c.dispenser) =
      cut (law h) (freshSource I) ∧
    emit (load (sealed E (outer c.start)) (emptyPort (Duo I))) (device c.dispenser) =
      clocksOnly (first h) (cut (law h) (freshSource I)) := by
  refine ⟨device_iso (c.isometry e),device_energy c.energy,c.same_register.2.2,
    c.independent_branch,?_,?_⟩
  · rw [from_memory,c.produces]
  rw [recorded_full c.stable,from_memory,c.produces]
end Layout

end ClockNetwork.Intervene.Carrier
