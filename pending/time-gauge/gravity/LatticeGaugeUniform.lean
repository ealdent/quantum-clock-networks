import LatticeGaugeForce

/-! # Uniform force limit on all gauges satisfying just the metric equation -/
noncomputable section
namespace ADM.Quantum.LatticeGauge
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced LatticeChart
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 800000


open LatticeShear
variable {S : Finset Site} {c : ℝ} (u : LatticeChart.Chart S 0 c)

/-- The quantifier over *all* lapse-shift pairs is inside the eventual bound. -/
theorem uniform_force (i : ↥S) (b : Fin 2) {U : Set ℝ} (hu : U ∈ 𝓝 (8/c)) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ N X, Matches u (t • unitCoord i b) N X →
      response u i.val.1.val (unitCoord i b) t N X / t^2 ∈ U := by
  classical
  let bad (t : ℝ) (N : R) (X : Vec R) := Matches u (t • unitCoord i b) N X ∧
      response u i.val.1.val (unitCoord i b) t N X / t^2 ∉ U
  have choose_bad (t : ℝ) : ∃ (N : R) (X : Vec R),
      (Matches u (t • unitCoord i b) N X ∨ N = (-4/c:ℝ) • (1:R)) ∧
      ((∃ A B, bad t A B) → bad t N X) := by
    by_cases he : ∃ A B, bad t A B
    · obtain ⟨A,B,h⟩ := he
      exact ⟨A,B,Or.inl h.1,fun _ => h⟩
    · exact ⟨_,0,Or.inr rfl,fun h => (he h).elim⟩
  choose N X hg hb using choose_bad
  have e := force_limit u i b N X (lapse_limit u _ N X (Eventually.of_forall hg))
  rw [show -2 * (-4/c) = 8/c by ring] at e
  filter_upwards [e.eventually (eventually_mem_set.mpr hu)] with t ht A B hm
  by_contra h
  exact (hb t ⟨A,B,hm,h⟩).2 ht

theorem forced (i : ↥S) (b : Fin 2) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ N X, Matches u (t • unitCoord i b) N X →
      response u i.val.1.val (unitCoord i b) t N X ≠ 0 := by
  have hn : (8:ℝ)/c ≠ 0 := div_ne_zero (by norm_num) u.branch
  have he := uniform_force u i b (U := {x | x ≠ 0}) (eventually_ne_nhds hn)
  filter_upwards [he] with t ht N X hh hz
  exact ht N X hh (by rw [hz,zero_div])

#print axioms uniform_force
#print axioms forced

end ADM.Quantum.LatticeGauge
