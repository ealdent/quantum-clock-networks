import Total
import Distinct

/- **Different spacetimes in one theory without a time.** The total energy of the waves and the clocks is one operator. For each of finitely many different spacetimes there is a state in which this energy has a sharp value, so that nothing changes. The clocks tell these states apart: in the state for one spacetime their joint readings are those of a moment of this spacetime, and of no moment of any other one. No one has to say when the clocks are read. -/
namespace Resting
open Clocks Proper Definite Dials Untimed Joined Stilled Capped Total Distinct
open Filter Topology MeasureTheory

/-- The height on the axis for the spacetimes of the two kinds. -/
noncomputable def ridge : (ℝ × ℝ) ⊕ List (ℂ × ℝ) → ℝ → ℝ := Sum.elim (fun p τ => Real.log (Twisted.shape p.1 p.2 false false τ)) Weber.rise

theorem fair_tame : ∀ G, Fair G → Tame (Sum.elim (fun p => Entire.height p.1 p.2) tall G) (Sum.elim (fun p τ ρ => Tempo.tempo p.1 p.2 ρ τ) quick G) (Sum.elim (fun p => Priced.worth p.1 p.2) Fleet.energy G) (ridge G)
  | Sum.inl _, f => turned_tame f.1 f.2
  | Sum.inr _, ⟨_, ξ0, hQ⟩ => train_tame (positive ξ0 hQ)

/-- **The watch on the axis fixes the spacetime.** Two spacetimes of these kinds with the same height on the axis are the same. -/
theorem ridge_fix : ∀ G G', Fair G → Fair G' → (∀ τ, 0 ≤ τ → ridge G' τ = ridge G τ) → shape G = shape G'
  | Sum.inl p, Sum.inl p', f, f', h => by
    obtain ⟨a, b⟩ := Readings.same_axis f'.1 f'.2 f.1 f.2 fun τ t => Real.log_injOn_pos (Readings.shape_pos f'.1 f'.2 τ) (Readings.shape_pos f.1 f.2 τ) (h τ t)
    show Entire.spacetime p.1 p.2 = Entire.spacetime p'.1 p'.2
    rw [a, b]
  | Sum.inr Q, Sum.inr Q', ⟨_, ξ0, hQ⟩, ⟨_, ξ0', hQ'⟩, h => by
    obtain ⟨a, b⟩ := Readings.same_wave (positive ξ0 hQ) (positive ξ0' hQ') h
    have a' : tall Q' = tall Q := by unfold tall; rw [a]
    have b' : quick Q' = quick Q := by unfold quick; rw [b]
    show Curvature.metric (tall Q) (quick Q) = Curvature.metric (tall Q') (quick Q')
    rw [a', b']
  | Sum.inl _, Sum.inr _, f, ⟨_, ξ0, hQ⟩, h => absurd h (Unlike.kinds f.1 f.2 (positive ξ0 hQ))
  | Sum.inr _, Sum.inl _, ⟨_, ξ0, hQ⟩, f, h => absurd (fun τ t => (h τ t).symm) (Unlike.kinds f.1 f.2 (positive ξ0 hQ))

/-- **One total energy, one unchanging state for each spacetime, and clocks that tell which one it is.** Take any finite number of different spacetimes of the two kinds. They solve Einstein's equations. For any errors there are finitely many places for clocks such that the following holds. The waves and the clocks have one total energy, the same operator for all these spacetimes. For each spacetime there is a state of the whole, of length one, on which the total energy acts like a number. With a probability of at least `1 - η` the joint reading of the clocks in this state is that of a moment of this spacetime, and of no moment of any of the other ones, up to `δ`. No moment is special. And the rate of time at any further places is that of the metric at the moment that the clocks show. -/
theorem rests_apart {S : Type*} [Fintype S] (G : S → (ℝ × ℝ) ⊕ List (ℂ × ℝ)) (fair : ∀ k, Fair (G k)) (ne : ∀ k k', k ≠ k' → shape (G k) ≠ shape (G k')) {b : ℝ} (hb : 1 / 2 < b) {I : Type*} [Fintype I] {σ : I → ℝ} (σ0 : ∀ i, 0 < σ i)
    {κ η δ₀ τ : ℝ} (κ0 : 0 < κ) (η0 : 0 < η) (δ0 : 0 < δ₀) (τ0 : 0 ≤ τ) :
    (∀ k (i j : Fin 4) (x : Fin 4 → ℝ), 0 < x 1 → Curvature.ricci (shape (G k)) i j x = 0) ∧
      ∃ (m : ℕ) (ρ : Fin m → ℝ), (∀ j, 0 < ρ j) ∧ ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
        Found hb (fun k k' => k ≠ k') κ η δ τ ρ σ (fun k T j => ∫ t in (0 : ℝ)..T, √(-shape (G k) ![t, ρ j, 0, 0] 0 0)) fun k i t => √(-shape (G k) ![t, σ i, 0, 0] 0 0) := by
  refine ⟨fun k => fair_empty _ (fair k), ?_⟩
  obtain ⟨m, ρ, ρ0, δ, d0, B, mB, vB, sep⟩ := enough (fun k => fair_tame _ (fair k)) (fun k k' kk h => ne k k' kk (ridge_fix _ _ (fair k) (fair k') h)) (span I κ η τ)
  refine ⟨m + 1, ρ, ρ0, min δ δ₀, lt_min d0 δ0, min_le_right _ _, ?_⟩
  simp only [shape_rate]
  exact found hb (fun k => fair_known _ (fair k)) ρ0 0 σ0 κ0 η0 (lt_min d0 δ0) τ0 mB vB fun k k' kk t ht tB t' t0 => by
    obtain ⟨j, hj⟩ := sep k k' kk t ht tB t' t0
    exact ⟨j, (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two).trans_lt hj⟩

#print axioms fair_tame
#print axioms ridge_fix
#print axioms rests_apart
end Resting
