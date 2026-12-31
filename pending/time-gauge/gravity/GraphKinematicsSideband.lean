import GraphKinematicsCorrelation

/-! # Detecting each atom separately by frequency offsets -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

namespace Marker

structure Sideband (m : ℕ) (z a b u x v y : ℕ → ℂ) : Prop where
  norm : ∀ i, ‖z i‖ = 1
  injective : Function.Injective z
  sa : Summable a
  sb : Summable b
  negQ : Tendsto (fun n => u n - atoms a (fun i => (z i)⁻¹) n) atTop (𝓝 0)
  negD : Tendsto (fun n => x n - atoms b (fun i => (z i)⁻¹) n) atTop (𝓝 0)
  posQ : Tendsto (fun n => v n - atoms (fun i => a i * z i ^ m) z n) atTop (𝓝 0)
  posD : Tendsto (fun n => y n - atoms (fun i => b i * z i ^ m) z n) atTop (𝓝 0)

def mixed (a b : ℕ → ℂ) (i : ℕ) := 2 * (a i * b i)

theorem Sideband.limit {m : ℕ} {z a b u x v y : ℕ → ℂ}
    (h : Sideband m z a b u x v y) {B : ℝ}
    (hv : ∀ n, ‖v n‖ ≤ B) (hy : ∀ n, ‖y n‖ ≤ B) :
    Tendsto (mean (fun n => x n * v n + u n * y n)) atTop (𝓝 (atoms (mixed a b) z m)) := by
  have h₁ := product_limit h.sb (twist h.sa h.norm m) h.norm h.injective h.negD h.posQ hv
  have h₂ := product_limit h.sa (twist h.sb h.norm m) h.norm h.injective h.negQ h.posD hy
  have ht := h₁.add h₂
  rw [←(product_sum h.sb (twist h.sa h.norm m)).tsum_add
    (product_sum h.sa (twist h.sb h.norm m))] at ht
  have he (i : ℕ) : b i * (a i * z i ^ m) + a i * (b i * z i ^ m) =
      mixed a b i * z i ^ m := by unfold mixed; ring
  simp_rw [he] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [mean,Finset.sum_add_distrib,smul_add]

theorem separated {z a b : ℕ → ℂ} (ha : Summable a) (hb : Summable b)
    (hz : ∀ i, ‖z i‖ = 1) (hinj : Function.Injective z)
    (ht : ∀ m, atoms (mixed a b) z m = 0) (i : ℕ) :
    a i * b i = 0 := by
  have hx := atoms_zero ((product_sum ha hb).mul_left 2) hz hinj ht i
  exact (mul_eq_zero.mp hx).resolve_left (by norm_num)

end Marker
#print axioms Marker.Sideband.limit
#print axioms Marker.separated
end ADM.GraphKinematics
