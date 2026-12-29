import DustPolarized
import DustConvolution

/-! # The coefficient of a product of two dust generators

A finite antidiagonal sum pairs each mixed commutator with its
polarization partner. The resulting shift has the convolution square
of the lapse weight. No convergence hypothesis enters.
-/
noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler Finset
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

private theorem vector_smul (z : Q) (X : Vec R) (c : ℝ) :
    Symbol.v (g z) (phi z) (c • X) = c • Symbol.v (g z) (phi z) X := by
  apply Prod.ext
  · funext i j
    simp only [Symbol.v, Prod.smul_fst, Pi.smul_apply, lie, Derivation.map_smul,
      smul_mul_assoc, mul_smul_comm, ← smul_add, Finset.smul_sum]
  · simp only [Symbol.v, Prod.smul_snd, Electric.Chart.dir, Pi.smul_apply,
      smul_mul_assoc, Finset.smul_sum]

private theorem tangent_smul (z : Q) (X : Vec R) (c : ℝ) :
    (tangent (c • X)).X z = c • (tangent X).X z := by
  rw [tangent_X, tangent_X, vector_smul]
  exact map_smul packLinear _ _

theorem spatial_smul (X : Vec R) (c : ℝ) : spatial (c • X) = c • spatial X := by
  apply LinearMap.ext
  intro ψ
  apply Subtype.ext
  funext z
  obtain ⟨a,b,rfl⟩ := Domain.cases _ ψ
  rw [LinearMap.smul_apply, Submodule.coe_smul_of_tower, Pi.smul_apply]
  simp only [spatial_apply, D, shift_wave, tangent_smul, map_smul, smul_eq_mul,
    Complex.real_smul, Complex.ofReal_mul]
  ring

def spatialLinear : Vec R →ₗ[ℝ] Module.End ℝ Wave where
  toFun := spatial
  map_add' := spatial_add
  map_smul' c X := spatial_smul X c

theorem spatial_weight_sum {ι : Type} (s : Finset ι) (a : ι → L) (X : Vec R) (ψ : Wave) (z : Q) :
    (∑ i ∈ s, (spatial (region.read z (a i) • X) ψ).val z) =
      (spatial (region.read z (∑ i ∈ s, a i) • X) ψ).val z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty, map_zero, zero_smul, show spatial 0 = 0 from map_zero spatialLinear]
    rfl
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, map_add, add_smul, spatial_add, LinearMap.add_apply, ih]
    rfl

theorem polarized_sum (u : Interaction) (Λ : ℝ) (T f : R) (W : ℕ → L)
    (h : ∀ i, Ultralocal (W i)) (n : ℕ) (ψ : Wave) (z : Q) :
    (∑ i ∈ antidiagonal n, (C u Λ T f (W i.1) (W i.2) ψ).val z) =
      (spatial (region.read z (∑ i ∈ antidiagonal n, W i.1 * W i.2) •
        (g z).metricShift f T) ψ).val z := by
  have e := sum_congr (s₁ := antidiagonal n) rfl
    (fun i _ => polarized u Λ T f (W i.1) (W i.2) (h i.1) (h i.2) ψ z)
  have s := DustSeries.swap_sum n (fun i j => (C u Λ T f (W i) (W j) ψ).val z)
  rw [sum_add_distrib, ← s, ← two_mul, ← Finset.mul_sum,
    spatial_weight_sum (antidiagonal n) (fun i : ℕ × ℕ => W i.1 * W i.2) ((g z).metricShift f T) ψ z] at e
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) e

#print axioms spatialLinear
#print axioms spatial_weight_sum
#print axioms polarized_sum
end ADM.Quantum.Dust
