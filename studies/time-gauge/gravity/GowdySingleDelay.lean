import GowdySingleReports

/-! # Signed area change and both endpoints away from the diagonal

Neither a lower bound on the delay nor exclusion of equal-area pairs
is needed to specify this one preparation and measurement.
-/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Set
open Endpoints.Tomography (logs logs_continuous)
open scoped Classical

def elapsed (z : Point) := z.2.val - z.1.val
theorem elapsed_cont : Continuous elapsed :=
  (continuous_subtype_val.comp continuous_snd).sub (continuous_subtype_val.comp continuous_fst)

theorem elapsed_report (K : Set Point) : Identifiable K elapsed := by
  refine ⟨elapsed_cont.continuousOn,?_⟩
  intro z _ w _ h
  rcases h with rfl | ⟨a,b⟩
  · rfl
  simp only [elapsed,a,b,sub_self]

variable {K : Set Point} {x : ℝ → fixed} {T : ℝ → Reader}

theorem Faithful.away (h : Faithful K x T) {η : ℝ} (hη : 0 < η) :
    UniformRate {z ∈ K | η ≤ |elapsed z|} x T := by
  intro δ hd
  let D := {p : Point × Point | η ≤ |elapsed p.1| ∧ δ ≤ dist (logs p.1) (logs p.2)}
  have hD : Forbidden K D := by
    refine ⟨(isClosed_le continuous_const (elapsed_cont.comp continuous_fst).abs).inter
      (isClosed_le continuous_const
        ((logs_continuous.comp continuous_fst).dist (logs_continuous.comp continuous_snd))),?_⟩
    intro z _ w _ hb he
    have hz : η ≤ |elapsed z| := he.1
    have hw : δ ≤ dist (logs z) (logs w) := he.2
    rcases hb with rfl|⟨a,_⟩
    · rw [dist_self] at hw
      exact hd.not_ge hw
    simp only [elapsed,a,sub_self,abs_zero] at hz
    exact hη.not_ge hz
  obtain ⟨C,hC,hu⟩ := h D hD
  refine ⟨C,hC,fun r hr z hz => ?_⟩
  have he : (T r).failure (x r) z δ = (T r).penalty (x r) z D := by
    unfold Reader.failure risk Reader.penalty
    apply congrArg
    ext i
    simp only [missed,Finset.mem_filter,Finset.mem_univ,true_and,D,Set.mem_setOf_eq,hz.2,
      show ∀ u : Pair, logs (restore u) = u from fun u => by
        simp [logs,restore,Real.log_exp] ]
  exact he.trans_le (hu r hr z hz.1)

theorem Faithful.elapsed_rate (h : Faithful K x T) (hv : Within K T) (hc : IsCompact K) :
    Reports K x T elapsed := h.reports hv hc (elapsed_report K)

#print axioms Faithful.away
#print axioms Faithful.elapsed_rate

end ADM.Gowdy.Single
