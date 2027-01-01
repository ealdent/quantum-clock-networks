import ModularTime.AreaLevelCircle

/-! Pass from conditional polynomial laws on upper level sets to separation
in the ordinary real slopes. The lift is not assumed to have a bounded winding. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Level
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {P : Type*} [MeasurableSpace P] {μ : Measure P} {q : ℕ}
    {u z : P → ℝ}

/-- Full polynomial output law after any restriction to the top of the radius. -/
def Conditional (μ : Measure P) (u z : P → ℝ) (q : ℕ) : Prop :=
  ∃ φ : P → ℝ, Measurable φ ∧ (∀ᵐ p ∂μ, ∀ b, cos (φ p+b)=cos (-z p/4+b)) ∧
    ∀ a, 0 < μ {p | a < u p} →
      ∃ v : Fin q → EuclideanSpace ℂ (Fin q), (∑ j, ‖v j‖^2=1) ∧
        (μ.restrict {p | a < u p}).map φ = μ {p | a < u p} • Spectral.law v

def Covers (u z : P → ℝ) : Prop :=
  ∀ a, (∃ p, a < u p) → ∀ m d : ℝ, 0 ≤ d → d < 4*π →
    ∃ p, a < u p ∧ d < |z p-m|

theorem unroll {m t z d : ℝ}
    (he : cos (t+m/4)=cos (-z/4+m/4))
    (ht : cos (t+m/4) < cos (d/4)) (hd : d < 4*π) :
    d < |z-m| := by
  by_contra! h
  have h₁ := cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ |z-m|/4 by positivity) (show d/4 ≤ π by linarith)
    (show |z-m|/4 ≤ d/4 by linarith)
  rw [show |z-m|/4=|(z-m)/4| by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)],cos_abs] at h₁
  rw [he,show -z/4+m/4= -((z-m)/4) by ring,cos_neg] at ht
  exact ht.not_ge h₁

theorem covers [TopologicalSpace P] [μ.IsOpenPosMeasure]
    (h : Conditional μ u z q) (hc : Continuous u) : Covers u z := by
  obtain ⟨φ,hφ,hz,hl⟩ := h
  intro a ha m d hd hu
  have hp := (isOpen_lt continuous_const hc).measure_pos μ ha
  obtain ⟨v,hv,he⟩ := hl a hp
  let s := {t : ℝ | cos (t+m/4) < cos (d/4)}
  have hs : MeasurableSet s := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hh : 0 < (μ.restrict {p | a < u p}).map φ s := by
    rw [he,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_pos hp.ne' (law_gap v hv m hd hu).ne'
  rw [Measure.map_apply hφ hs,Measure.restrict_apply (hφ hs)] at hh
  by_contra! hn
  apply hh.ne'
  apply measure_mono_null _ (ae_iff.mp hz)
  intro p hps hzp
  exact (hn p hps.2).not_gt (unroll (hzp (m/4)) hps.1 hu)

end ModularTime.Gowdy.HistoryReader.Level
