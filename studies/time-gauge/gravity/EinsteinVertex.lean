import EinsteinVertexMixed
import EinsteinVertexPolarization

/-! From the actual ADM scalar curvature on positive metric curves to a
nonzero trilinear response of normalized TT waves at every frequency. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

open LatticeTT

theorem triangle_limit {n : ℕ} (hn : 0 < n) (s : ℝ) :
    Tendsto (mixed s (wave₁ n) (wave₂ n) (wave₃ n)) (𝓝[≠] 0)
      (𝓝 (Real.exp s * (697/100 * (n:ℝ)^2))) := by
  rw [← vertex_triangle hn]
  exact mixed_limit (PhysicalTT.mode (tt₁ n) _) (PhysicalTT.mode (tt₂ n) _)
    (PhysicalTT.mode (tt₃ n) _) s

theorem triangle_response {n : ℕ} (hn : 0 < n) (s : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < mixed s (wave₁ n) (wave₂ n) (wave₃ n) t :=
  (triangle_limit hn s).eventually (lt_mem_nhds (by positivity))

/-- Existence of an actual normalized polarization channel in the fixed
catalog, with a uniform lower bound on the magnitude of its slope. -/
theorem basis_response {n : ℕ} (hn : 0 < n) (s : ℝ) :
    ∃ (i j l : Fin 2) (V : ℝ), (697/100 * (n:ℝ)^2)^2 ≤ 8 * V^2 ∧
      ∀ a b c : ℝ, Tendsto
        (mixed s (tensor (k₁ n) (pol (k₁ n) i) a)
          (tensor (k₂ n) (pol (k₂ n) j) b)
          (tensor (k₃ n) (pol (k₃ n) l) c))
        (𝓝[≠] 0) (𝓝 (Real.exp s * (-V * Real.sin (a+b+c)))) := by
  obtain ⟨i,j,l,h⟩ := exists_pol_sq hn
  refine ⟨i,j,l,_,h,fun a b c => ?_⟩
  rw [← pol_phase hn i j l a b c]
  exact mixed_limit (PhysicalTT.mode (pol_tt (ne₁ hn) i) a)
    (PhysicalTT.mode (pol_tt (ne₂ hn) j) b) (PhysicalTT.mode (pol_tt (ne₃ hn) l) c) s

#print axioms triangle_limit
#print axioms triangle_response
#print axioms basis_response
end ADM.Quantum.EinsteinVertex
