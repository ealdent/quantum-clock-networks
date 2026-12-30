import Lumped
import Priced

/- **The rate of clocks for both polarizations comes out of the quantum theory.** `Lumped` proves that the determinants of the averages go to `e^{2γ}`. This file shows that the determinants, observed on the state with both polarizations, are sharp at large scales. So the state itself has the number `e^{2γ}` in it. -/
namespace Rated
open Swaps Mirror Weave Entries Glide Evolve Faithful Large Firm Offaxis Determinants Turns Twisted Priced Tempo
open Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ}

/-- **Determinants of averages are sharp**, in every state with a definite geometry and for every order of the operators. -/
theorem determinant_sharp {S : ℝ → ℝ → Waves} {μ : Bool → Bool → ℝ → ℂ} (H : Solid S μ) {r : ℝ} (hr : 1 / 2 < r) (cont : ∀ a b, Continuous (μ a b)) {K : ℝ} (bd : ∀ a b τ, ‖μ a b τ‖ ≤ K) (x : ℝ × ℝ) (hx : x.1 ≠ 0) {q : Fin n → Fin n → ℝ → Bool × Bool → ℂ} (hq : ∀ i j b, Continuous fun φ => q i j φ b) {ord : List (Fin n)} (nd : ord.Nodup) (full : ∀ i, i ∈ ord) (κ : ℝ) :
    (fun c => determinant hr c q x ord (S c κ) - classical (shaped μ) q x • into (S c (κ + 2 * r * n))) =o[atTop] Firm.size S := by
  have len : ord.length = n := by
    have := List.toFinset_card_of_nodup nd
    rw [Finset.eq_univ_iff_forall.mpr fun i => List.mem_toFinset.mpr (full i), Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have one := fun σ : Equiv.Perm (Fin n) => (products_sharp H hr cont bd (fun _ => x) (fun _ => hx) (fun i b => hq i (σ i) b) nd full κ).const_smul_left (((Equiv.Perm.sign σ : ℤ) : ℂ))
  refine (IsLittleO.sum fun σ (_ : σ ∈ Finset.univ) => one σ).congr_left fun c => ?_
  rw [determinant, classical_sum, Finset.sum_smul, ← Finset.sum_sub_distrib, len]
  exact Finset.sum_congr rfl fun σ _ => by simp only [Pi.smul_apply, smul_sub, mul_smul]

/-- A damping, seen in the larger space. -/
theorem into_damp {S : ℝ → ℝ → Waves} {κ κ' : ℝ} {e : ℂ} (h : (fun c => S c κ' - e • S c κ) =o[atTop] Firm.size S) (d : ℂ) : (fun c => d • into (S c κ') - (d * e) • into (S c κ)) =o[atTop] Firm.size S := by
  have : (fun c => into (S c κ' - e • S c κ)) =o[atTop] Firm.size S := IsLittleO.of_norm_left (h.norm_left.congr_left fun c => (into.norm_map _).symm)
  refine (this.const_smul_left d).congr_left fun c => ?_
  simp only [Pi.smul_apply, map_sub, map_smul, smul_sub, mul_smul]

section state
variable {α ν : ℝ} (α0 : 0 < α) (ν0 : 0 < ν)

/-- The metric on the axis, as a function with complex values. -/
noncomputable abbrev axial (α ν : ℝ) (a b : Bool) (τ : ℝ) : ℂ := (shape α ν a b τ : ℂ)

include α0 ν0

/-- **The determinants are sharp in the state with both polarizations.** Each of them multiplies the state by a number, times the damping that the energy gives. -/
theorem turned_determinant {r : ℝ} (hr : 1 / 2 < r) (x : ℝ × ℝ) (hx : x.1 ≠ 0) {q : Fin n → Fin n → ℝ → Bool × Bool → ℂ} (hq : ∀ i j b, Continuous fun φ => q i j φ b) {ord : List (Fin n)} (nd : ord.Nodup) (full : ∀ i, i ∈ ord) (κ : ℝ) :
    (fun c => determinant hr c q x ord (turned α ν c κ) - (classical (axial α ν) q x * (Real.exp (-(2 * r * n * worth α ν)) : ℂ)) • into (turned α ν c κ)) =o[atTop] Firm.size (turned α ν) := by
  obtain ⟨K, bd⟩ := tones_bounded α0 ν0
  have e : shaped (tones α ν) = axial α ν := by
    funext a b τ
    exact shaped_tones α0 ν0 τ a b
  have u := determinant_sharp (turned_solid α0 ν0) hr (tones_continuous α0 ν0) bd x hx hq nd full κ
  rw [e] at u
  have w := into_damp (turned_energy α0 ν0 κ (k := 2 * r * n) (by positivity)) (classical (axial α ν) q x)
  exact (u.add w).congr_left fun c => by abel

/-- **The rate of clocks away from the axis comes out of the quantum theory, for both polarizations.** At each event there is a sequence of numbers with the limit `e^{2γ}`. The number `N` in it is the sharp value of a determinant with `2N` rows, for every order of the operators in its products. -/
theorem clock_rate {r : ℝ} (hr : 1 / 2 < r) {ρ : ℝ} (ρ0 : 0 < ρ) (τ : ℝ) :
    ∃ d : ℕ → ℂ, Tendsto d atTop (𝓝 (Real.exp (2 * tempo α ν ρ τ) : ℂ)) ∧ ∀ N, ∀ ord : List (Fin (N + N)), ord.Nodup → (∀ i, i ∈ ord) → ∀ κ,
      (fun c => determinant hr c (mode N) (ρ, τ) ord (turned α ν c κ) - (d N * (Real.exp (-(2 * r * (N + N : ℕ) * worth α ν)) : ℂ)) • into (turned α ν c κ)) =o[atTop] Firm.size (turned α ν) :=
  ⟨_, Lumped.rate_limit α0 ν0 ρ0 τ, fun N _ nd full κ => turned_determinant α0 ν0 hr (ρ, τ) ρ0.ne' (mode_continuous N) nd full κ⟩
end state

#print axioms determinant_sharp
#print axioms into_damp
#print axioms turned_determinant
#print axioms clock_rate
end Rated
