import GowdyRenormSlope

/-!
# Renormalized coefficients on the whole positive-frequency tower

The instant and the time integral have different ultraviolet tests.
All statements use one real oscillator for each k = n+1.
-/
noncomputable section
namespace ADM.Gowdy.Renorm
open UV (freq)
open Filter
open scoped Topology

variable {s t a b : ℝ}

theorem instantaneous (hs : 0 < s) (ht : 0 < t) :
    Summable (fun n => |(raw (freq n) s t).mean - counter (freq n) t|) ∧
    (∀ d : ℝ, Summable (fun n => (raw (freq n) s t).mean - (freq n/2 + d/freq n)) ↔
      d = 1/(16*t^2)) ∧
    Tendsto (fun n => ‖(raw (freq n) s t).pair‖ ^ 2) atTop (𝓝 (1/(16*t^2))) ∧
    ¬ Summable (fun n => ‖(raw (freq n) s t).pair‖ ^ 2) :=
  ⟨mean_summable hs ht,subtraction_iff hs ht,pair_limit hs ht,pair_not_summable hs ht⟩

theorem accumulated (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
    Summable (fun n => |(integrated (freq n) s a b).mean - integratedCounter (freq n) a b|) ∧
    (∀ d : ℝ, Summable (fun n => (integrated (freq n) s a b).mean -
      ((b-a)*freq n/2 + d/freq n)) ↔ d = (1/a-1/b)/16) ∧
    Summable (fun n => ‖(integrated (freq n) s a b).pair‖ ^ 2) :=
  ⟨integrated_mean_summable hs ha hb,integrated_subtraction_iff hs ha hb,
    integrated_pair_summable hs ha hb⟩

theorem regularity (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (meanChange s a) (meanRate s t) t ∧
    ContinuousAt (pairVector s a) t ∧
    (∀ n, HasDerivAt (fun u => (integrated (freq n) s a u).pair) (raw (freq n) s t).pair t) ∧
    Tendsto (fun u => ‖slope (pairVector s a) t u‖) (𝓝[≠] t) atTop ∧
    ¬ DifferentiableAt ℝ (pairVector s a) t :=
  ⟨meanChange_deriv hs ha ht,pairVector_continuous hs ha ht,
    fun n => integrated_pair_deriv (UV.freq_pos n) s ha ht, slope_diverges hs ha ht,
    pairVector_not_differentiable hs ha ht⟩

#print axioms instantaneous
#print axioms accumulated
#print axioms regularity
end ADM.Gowdy.Renorm
