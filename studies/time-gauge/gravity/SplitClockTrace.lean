import SplitClockGram

/-! # A common trace bound for every fixed initial segment of tests -/
noncomputable section
namespace ADM.Split.Clock
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitWick.Grid SplitWick.Recovery
open scoped InnerProductSpace ComplexConjugate
variable {β κ : Type} {B : ℕ → Op β κ} {V : ℝ}
open Escape Hermite
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : ℕ → Type} [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace ℂ (K j)]
    {J : Poly β κ → H} {T : ∀ j, H →ₗ[ℂ] K j}

def images (J : Poly β κ → H) (B : ℕ → Op β κ) (V : ℝ)
    (T : ∀ j, H →ₗ[ℂ] K j) (u : Poly β κ) (k j : ℕ) :=
  T j (J (rung (B j) V u k))

theorem unit_mass (hp : 0 < V) (u : Poly β κ) (k j : ℕ) :
    ‖T j (unitRung J B V u k j)‖^2 = d V (images J B V T u) k j := by
  simp only [unitRung,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,inv_pow,Real.sq_sqrt (weight_pos hp k).le,
    d,images,div_eq_inv_mul]

theorem finite_mass (hJ : Realizes J) (h : GaussianMoments B V)
    (hs : Energy.Symmetric B) (hp : 0 < V) (ht : ∀ j, Slices (T j)) (u : Poly β κ) :
    ∃ C : ℝ, ∀ m : ℕ, ∀ᶠ j in atTop, ∑ k ∈ range m, d V (images J B V T u) k j ≤ C := by
  refine ⟨‖J u‖^2+1,fun m => ?_⟩
  have hb : ∀ᶠ j in atTop, ∀ i : Fin m,
      ∑ l : Fin m, ‖⟪unitRung J B V u i j,unitRung J B V u l j⟫_ℂ‖ ≤ ‖J u‖^2+1 :=
    eventually_all.mpr fun i => (row_limit hJ h hs hp u i).eventually_le_const
      (lt_add_of_pos_right _ one_pos)
  filter_upwards [hb] with j hj
  have hy := (ht j).trace m (fun i => unitRung J B V u i j) (‖J u‖^2+1) (by positivity) hj
  rw [←Fin.sum_univ_eq_sum_range]
  simpa only [unit_mass hp] using hy

#print axioms images
#print axioms unit_mass
#print axioms finite_mass

end ADM.Split.Clock
