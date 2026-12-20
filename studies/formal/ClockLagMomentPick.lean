import Formal.ClockLagMomentNodes

/-!
Fit positive weights on the same nodes to an arbitrary finite list of positive target moment multipliers. The nodes and weights work for every positive common dilation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagMoment
open Readout Resonance Register Offset Apparatus Grouped

open Filter Topology
open scoped Real Matrix
variable {N i j e a b k m n : ℕ} {h u δ p t x : ℝ} {S : Set ℝ}
open PortPoly (Witness)
open PortCut (Ordered changes candidates)

theorem choose (N : ℕ) (s : S.Finite) (v : ℝ → Keys N → ℝ)
    (g : ∀ p ∈ S, ∀ i, 0 < v p i) :
    ∃ h : ℝ, 0 < h ∧ h < 1 ∧ 0 < (kernel N h).det ∧
      ∀ p ∈ S, ∀ i, 0 < solve h (v p) i := by
  have a : ∀ᶠ h in 𝓝 (0:ℝ), h < 1 := gt_mem_nhds zero_lt_one
  have b : 0 < (kernel N 0).det := by simp [start]
  have c : ∀ᶠ h in 𝓝 (0:ℝ), 0 < (kernel N h).det :=
    (smooth N).matrix_det.continuousAt.eventually (lt_mem_nhds b)
  have d : ∀ᶠ h in 𝓝 (0:ℝ), ∀ p ∈ S, ∀ i, 0 < solve h (v p) i :=
    (eventually_all_finite s).mpr (fun p q => stays _ (g p q))
  have w : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h :=
    self_mem_nhdsWithin
  exact (w.and ((a.and (c.and d)).filter_mono nhdsWithin_le_nhds)).exists

theorem fit (N : ℕ) (s : S.Finite) (v : ℝ → Keys N → ℝ)
    (g : ∀ p ∈ S, ∀ i, 0 < v p i) :
    ∃ (h : ℝ) (m : Keys N → ℝ) (weight : ℝ → Keys N → ℝ), 0 < h ∧ h < 1 ∧
      (∀ i, 0 < m i) ∧ (∀ p ∈ S, ∀ j, 0 < weight p j) ∧
      ∀ p (δ : ℝ) (i : Keys N), (∑ j, weight p j * (node N h δ j)^i.val) =
        δ^i.val * m i * v p i := by
  obtain ⟨h,a,b,c,d⟩ := choose N s v g
  refine ⟨h,fun i => h^exponent N i * (kernel N h).det,
    fun p j => h^(j.val^2) * solve h (v p) j,a,b,fun _ => mul_pos (pow_pos a _) c,
    fun p u j => mul_pos (pow_pos a _) (d p u j),fun p δ i => ?_⟩
  rw [moments,mul_assoc (δ^i.val)]

end ClockNetwork.LagMoment
