import GowdySingleBlind
import GowdySingleContinuity

/-! # All estimable reports from the same readout on the full compact set -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Set
open scoped Classical

variable {Y : Type*} [MetricSpace Y] {K : Set Point} {f : Point → Y}
    {x : ℝ → fixed} {T : ℝ → Reader}

def Reader.reportRisk (R : Reader) (u : fixed) (f : Point → Y) (z : Point) (δ : ℝ) :=
  R.device.mass (evolve z.1 z.2 u)
    (Finset.univ.filter (fun j => δ ≤ dist (f z) (f (restore (R.table j)))))

def Reports (K : Set Point) (x : ℝ → fixed) (T : ℝ → Reader) (f : Point → Y) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
    ∀ z ∈ K, (T r).reportRisk (x r) f z δ ≤ C / Real.sqrt r

theorem Faithful.reports (h : Faithful K x T) (hv : Within K T) (hK : IsCompact K)
    (hf : Identifiable K f) : Reports K x T f := by
  intro δ hd
  let D := (K ×ˢ K) ∩ {p : Point × Point | δ ≤ dist (f p.1) (f p.2)}
  have hl : ContinuousOn (fun p : Point × Point => f p.1) (K ×ˢ K) :=
    hf.1.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hr : ContinuousOn (fun p : Point × Point => f p.2) (K ×ˢ K) :=
    hf.1.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hc : ContinuousOn (fun p : Point × Point => dist (f p.1) (f p.2)) (K ×ˢ K) :=
    continuous_dist.comp_continuousOn (hl.prodMk hr)
  have hD : Forbidden K D := by
    refine ⟨hc.preimage_isClosed_of_isClosed (hK.prod hK).isClosed isClosed_Ici,?_⟩
    intro z hz w hw he hw'
    have hb : δ ≤ dist (f z) (f w) := hw'.2
    rw [hf.2 z hz w hw he,dist_self] at hb
    exact hd.not_ge hb
  obtain ⟨C,hC,hu⟩ := h D hD
  refine ⟨C,hC,fun r hr z hz => ?_⟩
  have he : (T r).reportRisk (x r) f z δ = (T r).penalty (x r) z D := by
    unfold Reader.reportRisk Reader.penalty
    apply congrArg
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,D,mem_inter_iff,mem_prod,
      Set.mem_setOf_eq,hz,hv ⟨z,hz⟩ r i]
  exact he.trans_le (hu r hr z hz)

theorem Reports.learns (h : Reports K x T f) (hx : ∀ r : ℝ, 1 ≤ r → ‖x r‖ = 1) :
    Learns K f := by
  intro δ hd ε he
  obtain ⟨C,hC,hb⟩ := h δ hd
  let r := 1 + (C/ε)^2
  have hr : 1 ≤ r := le_add_of_nonneg_right (sq_nonneg _)
  have hp : C / Real.sqrt r < ε := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (zero_lt_one.trans_le hr)),
      mul_comm,←div_lt_iff₀ he]
    exact (Real.lt_sqrt (by positivity)).mpr (lt_one_add _)
  refine ⟨Detector.ofInstrument _ (hx r hr) (T r).device (T r).table,
    fun i => f (restore ((T r).table i)),?_⟩
  exact fun z hz => (hb r hr z hz).trans_lt hp

#print axioms Faithful.reports
#print axioms Reports.learns

end ADM.Gowdy.Single
