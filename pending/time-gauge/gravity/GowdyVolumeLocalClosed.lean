import GowdyVolumeLocalClosedIntegral

/-! # Closed differential and algebraic relations for pairs of L² fields

One common subsequence and one basepoint suffice for the whole line.
The increments converge on every fixed interval by boundedness of the
integral as a map on L². The separate algebraic equation requires no
global bounds or continuity of its pointwise coefficients.
-/
noncomputable section
namespace ADM.Gowdy.VolumeLocalClosed
open Filter Set MeasureTheory History
open scoped ENNReal
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

theorem closed_two (P B C : ℝ → S →L[ℂ] E) (hB : Continuous B) (hC : Continuous C) :
    IsClosed {q : Kin S × Kin S | HasLocal (fun t => P t (q.1 t))
      (fun t => B t (q.1 t) + C t (q.2 t))} := by
  apply IsSeqClosed.isClosed
  intro q p hq hp
  have hx : Tendsto (fun n => (q n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
  have hy : Tendsto (fun n => (q n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
  obtain ⟨φ,hφ,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  refine local_limit (F := fun n t => P t ((q (φ n)).1 t))
    (H := fun n t => B t ((q (φ n)).1 t) + C t ((q (φ n)).2 t))
    (fun a b => (local_integrable hB p.1 a b).add (local_integrable hC p.2 a b))
    (fun n => hq (φ n)) ?_ ?_
  · filter_upwards [ha] with t ht
    exact ((P t).continuous.tendsto _).comp ht
  intro a b
  have ht := ((interval_continuous hB a b).tendsto p.1).comp (hx.comp hφ.tendsto_atTop)
  have hu := ((interval_continuous hC a b).tendsto p.2).comp (hy.comp hφ.tendsto_atTop)
  rw [intervalIntegral.integral_add (local_integrable hB p.1 a b)
    (local_integrable hC p.2 a b)]
  refine (ht.add hu).congr fun n => ?_
  exact (intervalIntegral.integral_add (local_integrable hB (q (φ n)).1 a b)
    (local_integrable hC (q (φ n)).2 a b)).symm

theorem closed (P : S →L[ℂ] E) (B : ℝ → S →L[ℂ] E) (C : S →L[ℂ] E) (hB : Continuous B) :
    IsClosed {q : Kin S × Kin S | HasLocal (fun t => P (q.1 t))
      (fun t => B t (q.1 t) + C (q.2 t))} :=
  closed_two (fun _ => P) B (fun _ => C) hB continuous_const

theorem ae_closed_two (B P : ℝ → S →L[ℂ] E) :
    IsClosed {q : Kin S × Kin S | ∀ᵐ t : ℝ, B t (q.1 t) = P t (q.2 t)} := by
  apply IsSeqClosed.isClosed
  intro q p hq hp
  have hx : Tendsto (fun n => (q n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
  have hy : Tendsto (fun n => (q n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
  obtain ⟨φ,hφ,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  obtain ⟨ψ,hψ,hb⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hy.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  have he : ∀ᵐ t : ℝ, ∀ n, B t ((q n).1 t) = P t ((q n).2 t) := ae_all_iff.mpr hq
  filter_upwards [ha,hb,he] with t ht hu hm
  have h₁ := ((B t).continuous.tendsto _).comp (ht.comp hψ.tendsto_atTop)
  have h₂ := ((P t).continuous.tendsto _).comp hu
  exact tendsto_nhds_unique (h₁.congr fun n => hm (φ (ψ n))) h₂

theorem ae_closed (B : ℝ → S →L[ℂ] E) (P : S →L[ℂ] E) :
    IsClosed {q : Kin S × Kin S | ∀ᵐ t : ℝ, B t (q.1 t) = P (q.2 t)} :=
  ae_closed_two B (fun _ => P)

#print axioms closed_two
#print axioms closed
#print axioms ae_closed_two
#print axioms ae_closed

end ADM.Gowdy.VolumeLocalClosed
