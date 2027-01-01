import SliceFluxDecode

/-! # Identifying mixed derivatives from positive displacements alone -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
/-- Equality on a tail of positive displacements forces equal values and slopes. -/
theorem sampled_equal {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (he : ∀ᶠ n in atTop, f (amount n) = g (amount n)) : f 0 = g 0 ∧ a = b := by
  have hz : f 0 = g 0 := tendsto_nhds_unique_of_eventuallyEq
    (hf.continuousAt.tendsto.comp amount_zero) (hg.continuousAt.tendsto.comp amount_zero) he
  have hs : Tendsto amount atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨amount_zero,Eventually.of_forall fun n => (amount_pos n).ne'⟩
  refine ⟨hz,tendsto_nhds_unique_of_eventuallyEq
    (hf.tendsto_slope_zero.comp hs) (hg.tendsto_slope_zero.comp hs) ?_⟩
  filter_upwards [he] with n hn
  simp only [Function.comp_apply,zero_add,hn,hz]

theorem mixed_sample_equal {f g : ℝ → ℝ → ℝ}
    (hf : DifferentiableAt ℝ (fun s => f s 0) 0)
    (hg : DifferentiableAt ℝ (fun s => g s 0) 0)
    (hf' : DifferentiableAt ℝ (fun s => deriv (f s) 0) 0)
    (hg' : DifferentiableAt ℝ (fun s => deriv (g s) 0) 0)
    (he : ∀ᶠ n in atTop, DifferentiableAt ℝ (f (amount n)) 0 ∧
      DifferentiableAt ℝ (g (amount n)) 0 ∧
      ∀ᶠ m in atTop, f (amount n) (amount m) = g (amount n) (amount m)) :
    f 0 0 = g 0 0 ∧ deriv (fun s => f s 0) 0 = deriv (fun s => g s 0) 0 ∧
    deriv (fun s => deriv (f s) 0) 0 = deriv (fun s => deriv (g s) 0) 0 := by
  have hp := he.mono fun _ h =>
    sampled_equal h.1.hasDerivAt h.2.1.hasDerivAt h.2.2
  have hv := sampled_equal hf.hasDerivAt hg.hasDerivAt (hp.mono fun _ h => h.1)
  exact ⟨hv.1,hv.2,(sampled_equal hf'.hasDerivAt hg'.hasDerivAt (hp.mono fun _ h => h.2)).2⟩
#print axioms sampled_equal
#print axioms mixed_sample_equal

end ADM.Slice.GraphFlux.ProperNormal
