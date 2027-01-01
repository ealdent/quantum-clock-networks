import SplitHermite
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Bessel obstruction from asymptotically orthogonal Hermite vectors -/
noncomputable section
namespace ADM.Split.Hermite
open Finset
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Filter
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {V ρ : ℝ} {z α : ℂ} {u : ℕ → ℕ → H} {x : ℕ → H}

def test (z : ℂ) (V : ℝ) (u : ℕ → ℕ → H) (m j : ℕ) : H :=
  ∑ k ∈ range m, (P z V k / (weight V k : ℂ)) • u k j

private theorem coefficient (z α : ℂ) (V : ℝ) (k : ℕ) :
    conj (P z V k / (weight V k : ℂ)) * (P z V k * α) = (mass z V k : ℂ) * α := by
  rw [map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,←mul_assoc,Complex.conj_mul',
    mass,Complex.ofReal_div,Complex.ofReal_pow,div_mul_eq_mul_div]

theorem test_pair {m : ℕ} (hp : ∀ k ∈ range m,
    Tendsto (fun j => ⟪u k j, x j⟫_ℂ) atTop (𝓝 (P z V k * α))) :
    Tendsto (fun j => ⟪test z V u m j, x j⟫_ℂ) atTop
      (𝓝 ((((∑ k ∈ range m, mass z V k) : ℝ) : ℂ) * α)) := by
  simp only [test,sum_inner,inner_smul_left,Complex.ofReal_sum,Finset.sum_mul]
  refine tendsto_finset_sum _ fun k hk => ?_
  rw [←coefficient]
  exact (hp k hk).const_mul _

theorem test_gram (z : ℂ) (hV : 0 < V) (m : ℕ)
    (hu : ∀ k l : ℕ, Tendsto (fun j => ⟪u k j, u l j⟫_ℂ) atTop
      (𝓝 (if k = l then ((weight V k * ρ : ℝ) : ℂ) else 0))) :
    Tendsto (fun j => ⟪test z V u m j, test z V u m j⟫_ℂ) atTop
      (𝓝 ((((∑ k ∈ range m, mass z V k) : ℝ) : ℂ) * (ρ : ℂ))) := by
  apply test_pair
  intro k hk
  have he : P z V k * (ρ:ℂ) = ∑ l ∈ range m, (P z V l / (weight V l : ℂ)) *
      (if k = l then ((weight V k * ρ : ℝ) : ℂ) else 0) := by
    rw [sum_eq_single_of_mem k hk]
    · have hw : (weight V k : ℂ) ≠ 0 := by exact_mod_cast (weight_pos hV k).ne'
      rw [if_pos rfl,Complex.ofReal_mul,←mul_assoc,div_mul_cancel₀ _ hw]
    intro l _ hne
    rw [if_neg hne.symm,mul_zero]
  rw [he]
  simp only [test,inner_sum,inner_smul_right]
  exact tendsto_finset_sum _ fun l _ => (hu k l).const_mul _

theorem bessel_bound (hV : 0 < V) (hρ : 0 ≤ ρ) {C : ℝ} (hx : ∀ᶠ j in atTop, ‖x j‖ ≤ C)
    (hu : ∀ k l : ℕ, Tendsto (fun j => ⟪u k j, u l j⟫_ℂ) atTop
      (𝓝 (if k = l then ((weight V k * ρ : ℝ) : ℂ) else 0)))
    (hp : ∀ k : ℕ, Tendsto (fun j => ⟪u k j, x j⟫_ℂ) atTop (𝓝 (P z V k * α))) (m : ℕ) :
    ((∑ k ∈ range m, mass z V k) * ‖α‖)^2 ≤ (∑ k ∈ range m, mass z V k) * ρ * C^2 := by
  have hS : 0 ≤ ∑ k ∈ range m, mass z V k := sum_nonneg fun _ _ => mass_nonneg z hV _
  have hp' := (test_pair (m := m) fun k _ => hp k).norm.pow 2
  have hg' := (test_gram z hV m hu).norm.mul_const (C^2)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hS] at hp'
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hS,
    Real.norm_of_nonneg hρ] at hg'
  apply le_of_tendsto_of_tendsto hp' hg'
  filter_upwards [hx] with j hj
  have hcs := (norm_inner_le_norm (𝕜 := ℂ) (test z V u m j) (x j)).trans
    (mul_le_mul_of_nonneg_left hj (norm_nonneg _))
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_of_nonneg (norm_nonneg _),
    ←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hcs 2

/-- A bounded sequence cannot carry a nonzero Hermite evaluation profile.
No division by the limiting vector norm is needed. -/
theorem bessel_zero (hV : 0 < V) (hρ : 0 ≤ ρ)
    (hx : ∃ C : ℝ, ∀ᶠ j in atTop, ‖x j‖ ≤ C)
    (hu : ∀ k l : ℕ, Tendsto (fun j => ⟪u k j, u l j⟫_ℂ) atTop
      (𝓝 (if k = l then ((weight V k * ρ : ℝ) : ℂ) else 0)))
    (hp : ∀ k : ℕ, Tendsto (fun j => ⟪u k j, x j⟫_ℂ) atTop (𝓝 (P z V k * α))) : α = 0 := by
  obtain ⟨C,hC⟩ := hx
  by_contra hα
  have ha : 0 < ‖α‖^2 := pow_pos (norm_pos_iff.mpr hα) 2
  obtain ⟨m,hm⟩ := unbounded z hV (ρ * C^2 / ‖α‖^2)
  let S := ∑ k ∈ range m, mass z V k
  have hS : 0 < S := lt_of_le_of_lt (by positivity) hm
  have h := bessel_bound hV hρ hC hu hp m
  change (S * ‖α‖)^2 ≤ S * ρ * C^2 at h
  rw [mul_pow,sq S,mul_assoc,mul_assoc S ρ] at h
  exact (not_le_of_gt ((div_lt_iff₀ ha).mp hm)) ((mul_le_mul_iff_right₀ hS).mp h)

#print axioms test_pair
#print axioms test_gram
#print axioms bessel_bound
#print axioms bessel_zero
end ADM.Split.Hermite
