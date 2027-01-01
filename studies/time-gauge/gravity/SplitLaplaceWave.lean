import SplitLaplaceWaveMode
import SplitNyquist

/-! # The two actual finite normals on the same sequence of high-frequency profiles -/
noncomputable section
namespace ADM.Split.Laplace
open SplitLimit TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 970000
set_option maxRecDepth 3000
variable {n : ℕ} {k : ℤ}

open Dispersion (Nonalias cosMode direction oldSq newSq edge)

def edgeFrequency (j m : ℕ) : ℤ := (j:ℤ) + 10 - (m:ℤ)

theorem edgeFrequency_cast (j m : ℕ) : (edgeFrequency j m : ℝ) = edge j m :=
  (Dispersion.edge_integer j m).symm

/-- Unit cosine metric amplitude with no momentum. -/
def coefficient (e : E) (j m : ℕ) (δ : ℝ) : ℝ :=
  (FlatPair.degree (diagStep (W.index j)) 2 (grid (W.index j) e)).eval
    (direction (cosMode (W.index j) (edgeFrequency j m) δ) 0)

theorem edge_nonalias (m : ℕ) :
    ∀ᶠ j in atTop, Nonalias (W.index j) (edgeFrequency j m) := by
  filter_upwards [Dispersion.edge_band m] with j h
  rw [←edgeFrequency_cast] at h
  exact Dispersion.nonalias_of_band h.1 h.2

theorem edge_coefficients (m : ℕ) :
    ∀ᶠ j in atTop, ∀ δ : ℝ,
      coefficient (normal 1) j m δ = oldSq (mesh (W.index j)) (edge j m) / 4 ∧
      coefficient (normalEdge 1) j m δ = newSq (mesh (W.index j)) (edge j m) / 4 := by
  filter_upwards [edge_nonalias m] with j hj
  intro δ
  have ho := Dispersion.old_mode hj δ 1 0
  have he := edge_mode hj δ 1 0
  simp only [one_smul,zero_smul,edgeFrequency_cast,zero_pow (by decide : 2 ≠ 0),
    one_pow,mul_one,zero_add] at ho he
  exact ⟨ho,he⟩

theorem old_limit (m : ℕ) (δ : ℕ → ℝ) :
    Tendsto (fun j => coefficient (normal 1) j m (δ j)) atTop
      (𝓝 (7 * ((m:ℝ) + 1/2)^2 / 4)) := by
  refine ((Dispersion.oldSq_edge m).div_const 4).congr' ?_
  filter_upwards [edge_coefficients m] with j hj
  exact (hj (δ j)).1.symm

theorem edge_diverges (m : ℕ) (δ : ℕ → ℝ) :
    Tendsto (fun j => coefficient (normalEdge 1) j m (δ j)) atTop atTop := by
  refine ((Dispersion.newSq_edge m).atTop_div_const (by norm_num : (0:ℝ) < 4)).congr' ?_
  filter_upwards [edge_coefficients m] with j hj
  exact (hj (δ j)).2.symm

theorem edge_scaled (m : ℕ) (δ : ℕ → ℝ) :
    Tendsto (fun j => mesh (W.index j)^2 * coefficient (normalEdge 1) j m (δ j))
      atTop (𝓝 4) := by
  have h := (Dispersion.newSq_edge_scaled m).div_const 4
  rw [show (16:ℝ)/4 = 4 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [edge_coefficients m] with j hj
  rw [(hj (δ j)).2,mul_div_assoc]

/-- The phase can vary arbitrarily with the grid. -/
theorem nyquist (m : ℕ) (δ : ℕ → ℝ) :
    Tendsto (fun j => (edgeFrequency j m : ℝ)) atTop atTop ∧
    (∀ᶠ j in atTop,
      coefficient (normal 1) j m (δ j) = oldSq (mesh (W.index j)) (edge j m) / 4 ∧
      coefficient (normalEdge 1) j m (δ j) = newSq (mesh (W.index j)) (edge j m) / 4) ∧
    Tendsto (fun j => coefficient (normal 1) j m (δ j)) atTop
      (𝓝 (7 * ((m:ℝ) + 1/2)^2 / 4)) ∧
    Tendsto (fun j => coefficient (normalEdge 1) j m (δ j)) atTop atTop ∧
    Tendsto (fun j => mesh (W.index j)^2 * coefficient (normalEdge 1) j m (δ j))
      atTop (𝓝 4) := by
  refine ⟨?_,(edge_coefficients m).mono (fun j h => h (δ j)),old_limit m δ,
    edge_diverges m δ,edge_scaled m δ⟩
  simpa only [edgeFrequency_cast] using Dispersion.edge_top m

#print axioms edgeFrequency
#print axioms edgeFrequency_cast
#print axioms coefficient
#print axioms edge_nonalias
#print axioms edge_coefficients
#print axioms old_limit
#print axioms edge_diverges
#print axioms edge_scaled
#print axioms nyquist
end ADM.Split.Laplace
