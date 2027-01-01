import Offaxis

/- **The rate of clocks away from the axis.** The lengths at an event do not say everything about the geometry there. One more number is needed for the rate of clocks and for distances outwards, `e^γ`. In general relativity it is found from determinants. Take the averages of the metric on the axis over the instants `τ + ρ cos θ`, each multiplied by `e^{i(k-j)θ}` with `j` and `k` below `N`. They form a matrix with `2N` rows. For growing `N` its determinant goes to `e^{2γ}`. This file shows that all these determinants are sharp in the quantum theory. `Clockrate` proves the limit. -/
namespace Determinants
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Metric Crest Gathered Weber Crossed Coherent Words Reversed Large Firm Weighed Fleet Least Pulses Offaxis
open MeasureTheory Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ}

/-- **A determinant of averages, observed on a state.** The entry in the row `i` and the column `j` is the average with the weight `q i j` at the event `x`. In each product the operators act in the order `ord` of the rows. -/
noncomputable def determinant {r : ℝ} (hr : 1 / 2 < r) (c : ℝ) (q : Fin n → Fin n → ℝ → Bool × Bool → ℂ) (x : ℝ × ℝ) (ord : List (Fin n)) (u : Waves) : Space :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) • products hr c (fun i => q i (σ i)) (fun _ => x) ord u

/-- The same determinant for a classical metric on the axis. -/
noncomputable def classical (m : Bool → Bool → ℝ → ℂ) (q : Fin n → Fin n → ℝ → Bool × Bool → ℂ) (x : ℝ × ℝ) : ℂ := (Matrix.of fun i j => against m (q i j) x.1 x.2).det

theorem classical_sum (m : Bool → Bool → ℝ → ℂ) (q : Fin n → Fin n → ℝ → Bool × Bool → ℂ) (x : ℝ × ℝ) : classical m q x = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, against m (q i (σ i)) x.1 x.2 := by
  rw [classical, ← Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- **Determinants of averages are sharp**, for every order of the operators. -/
theorem determinant_many {L : List (ℂ × ℝ)} {ξ : ℝ} (ξ0 : 0 < ξ) (hL : ∀ p ∈ L, ξ ≤ p.1.re ∧ 0 ≤ p.2) {r : ℝ} (hr : 1 / 2 < r) (x : ℝ × ℝ) (hx : x.1 ≠ 0) {q : Fin n → Fin n → ℝ → Bool × Bool → ℂ} (hq : ∀ i j b, Continuous fun φ => q i j φ b) {ord : List (Fin n)} (nd : ord.Nodup) (full : ∀ i, i ∈ ord) :
    Tendsto (fun c => ‖crest (waves c L)‖⁻¹ * ‖determinant hr c q x ord (crest (waves c L)) - (classical (shaped (tones L)) q x * (Real.exp (-(2 * r * n * energy L)) : ℂ)) • into (crest (waves c L))‖) atTop (𝓝 0) := by
  have len : ord.length = n := by
    have := List.toFinset_card_of_nodup nd
    rw [Finset.eq_univ_iff_forall.mpr fun i => List.mem_toFinset.mpr (full i), Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have one := fun σ : Equiv.Perm (Fin n) => products_many ξ0 hL hr (fun _ => x) (fun _ => hx) (fun i b => hq i (σ i) b) nd full
  have all := tendsto_finset_sum Finset.univ fun σ _ => one σ
  simp only [Finset.sum_const_zero] at all
  refine squeeze_zero (fun c => by positivity) (fun c => ?_) all
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [determinant, classical_sum, Finset.sum_mul, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [len, mul_assoc, mul_smul, ← smul_sub, norm_smul]
  have s : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [s, one_mul]

/-- The trial with the number `j` below `2N`: the function `z^k` for the first direction, for `k < N`, and the same for the second direction. -/
noncomputable def step (N : ℕ) (j : Fin N ⊕ Fin N) (z : ℂ) (a : Bool) : ℂ := Sum.elim (fun k : Fin N => if a = false then z ^ (k : ℕ) else 0) (fun k : Fin N => if a = true then z ^ (k : ℕ) else 0) j

/-- The weight of the entry `(i, j)`: the product of two trials. -/
noncomputable def mode (N : ℕ) (i j : Fin (N + N)) (φ : ℝ) (b : Bool × Bool) : ℂ := conj (step N (finSumFinEquiv.symm i) (rim φ) b.1) * step N (finSumFinEquiv.symm j) (rim φ) b.2

theorem step_continuous (N : ℕ) (j : Fin N ⊕ Fin N) (a : Bool) : Continuous fun φ => step N j (rim φ) a := by
  rcases j with k | k <;> cases a <;> simp only [step, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false]
  · exact rim_continuous.pow _
  · exact continuous_const
  · exact continuous_const
  · exact rim_continuous.pow _

theorem mode_continuous (N : ℕ) (i j : Fin (N + N)) (b : Bool × Bool) : Continuous fun φ => mode N i j φ b := (Complex.continuous_conj.comp (step_continuous N _ b.1)).mul (step_continuous N _ b.2)

#print axioms classical_sum
#print axioms determinant_many
#print axioms step_continuous
#print axioms mode_continuous
end Determinants
