import TorusQuadraticSingularTransport
import TorusGravitonSampleDecoder

/-! No positive ensemble of Fock vectors reproduces the local statistics,
and no such nonzero ensemble can even be a part of the transported state. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Singular
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc End neutral vacuum Space)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Pair (left right restricted restricted_apply E_coord seated seated_cover down down_norm
  unitEntry state unit gain v Matched)
open Pair.Escape (project project_apply project_inner project_idem project_le project_distance
  mass_sum high high_injective high_bound floor_pos wave_floor approximate)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000

variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {μ : AllOcc}
  {s c a h t δ ε b : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S A : Finset Site}

variable {ι : Type*} {B : ℕ → Finset Site} {Y : ι → ↥neutral} {d : ℝ}

/-- An ensemble is given by amplitudes with the square roots of their
weights absorbed. This allows an arbitrary family of columns. -/
def mass (Y : ι → ↥neutral) (S : Finset Site) := ∑' i, ‖clear S (Y i)‖ ^ 2

theorem Vacates.mass_limit (hv : Vacates B)
    (hy : HasSum (fun i => ‖Y i‖^2) d) :
    Tendsto (fun n => mass Y (B n)) atTop (𝓝 d) := by
  have hd (n : ℕ) (i : ι) : ‖clear (B n) (Y i)‖^2 ≤ ‖Y i‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (project_le (Singular.quiet (B n)) (Y i)) 2
  have hs (n : ℕ) : Summable fun i => ‖clear (B n) (Y i)‖^2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hd n) hy.summable
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨F,hF⟩ := (hy.eventually (lt_mem_nhds hr)).exists
    have hlim : Tendsto (fun n => ∑ i ∈ F, ‖clear (B n) (Y i)‖^2)
        atTop (𝓝 (∑ i ∈ F, ‖Y i‖^2)) :=
      tendsto_finset_sum F fun i _ => (hv.strong (Y i)).norm.pow 2
    filter_upwards [hlim.eventually (lt_mem_nhds hF)] with n hn
    exact hn.trans_le ((hs n).sum_le_tsum F (fun _ _ => sq_nonneg _))
  intro r hr
  exact Eventually.of_forall fun n => (hasSum_le (hd n) (hs n).hasSum hy).trans_lt hr

/-- Even the individual two-slot vacuum probabilities exclude a density
representation for a nonzero time. -/
theorem no_mixture (w : Window u a) (ht : |t| ≤ a) (ht₀ : t ≠ 0)
    (hy : HasSum (fun i => ‖Y i‖^2) 1) :
    ¬ ∀ i : Site, ‖transport s c {i} 0 t (empty i) vacuum‖^2 = mass Y {i} := by
  intro h
  have he : 1 - Real.tanh t ^ 2 = 1 := by
    refine tendsto_nhds_unique ((high_limit s u.branch t).congr' ?_)
      (high_vacates.mass_limit hy)
    exact Eventually.of_forall fun n => (transport_empty w (high n) ht).symm.trans (h _)
  have hz : Real.tanh t = 0 := by nlinarith only [he]
  exact ht₀ (Pair.Sample.signal_anti.injective (by simp [Pair.Sample.signal,hz]))

/-- No nonzero normal part is dominated on all the finite vacancy tests.
No bound on initial particle count is assumed. -/
theorem no_mixed_part (w : Window u a) (ht : |t| ≤ a) (ht₀ : t ≠ 0)
    (x : ↥neutral) (hy : HasSum (fun i => ‖Y i‖^2) d)
    (hdom : ∀ n, mass Y (band n) ≤ ‖transport s c (band n) 0 t (clear (band n)) x‖^2) :
    d ≤ 0 := by
  simpa only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
    le_of_tendsto_of_tendsto' (band_vacates.mass_limit hy)
      ((transport_zero w ht ht₀ x).norm.pow 2) hdom

theorem maximal_gap (w : Window u a) (ht : |t| ≤ a) (ht₀ : t ≠ 0)
    (x : ↥neutral) (hy : HasSum (fun i => ‖Y i‖^2) 1) :
    Tendsto (fun n => mass Y (band n) -
      ‖transport s c (band n) 0 t (clear (band n)) x‖^2) atTop (𝓝 1) := by
  simpa using (band_vacates.mass_limit hy).sub ((transport_zero w ht ht₀ x).norm.pow 2)

#print axioms Vacates.mass_limit
#print axioms no_mixture
#print axioms no_mixed_part
#print axioms maximal_gap
end ADM.Quantum.Osgood.Quadratic.Singular
