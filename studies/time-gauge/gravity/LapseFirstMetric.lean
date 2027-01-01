import LapseFirstFlow
import LapseFirstADM

/-! # Metric shift and divergence suffice for the actual determinant response -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A D : Ω → R →ₗ[ℝ] ℝ}
  {d : Cap.Density Ω} {κ β : ℝ}
  {l m : R} (P : Patch l m)

open Cap (Cell ν sample)
open Wheeler

omit [InnerProductSpace ℂ F] in
theorem order_of_flow {x : Torus.State μ F} {X : Ω → Fin 3 → Cell → ℝ} {b : Ω → Cell → ℝ}
    (hf : ∀ᵐ z ∂μ, Flow (Cap.cap d z) (D z) (X z) (b z))
    (hi : Integrable (fun z => normBill (X z) (b z) * ρ x z) μ) :
    OrderOne x D := by
  refine ⟨_,hi,?_⟩
  filter_upwards [hf] with z hz p C hc hp
  have hn : 0 ≤ ρ x z := sq_nonneg _
  rw [abs_mul,abs_of_nonneg hn,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hz.bound hc hp) hn

variable (q : Cap.Ensemble Ω)

def shift (l m : R) (z : Ω) := (g (q.metricAt z)).metricShift l m
def shiftCost (l m : R) (z : Ω) :=
  normBill (fun i => sample (shift q l m z i)) (sample (chart.div (shift q l m z)))

theorem metric_flow (l m : R) (z : Ω) :
    Flow (Cap.cap q.volume z) (q.D l m z)
      (fun i => sample (shift q l m z i)) (sample (chart.div (shift q l m z))) := by
  refine ⟨fun i => Cap.sample_int _,Cap.sample_int _,fun p => ?_⟩
  rw [response]
  simp only [Electric.Chart.dir,Finset.sum_mul,map_sum,← Cap.sample_avg,shift]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards with y
    simp only [sample,map_mul,Cap.α_eval,Cap.cap,Cap.Ensemble.volume]
    ring
  · apply integral_congr_ae
    filter_upwards with y
    simp only [attenuation,sample,map_mul,map_sub,map_ofNat,Cap.α_eval,
      Cap.cap,Cap.Ensemble.volume,attenuate]

variable {q}

theorem actual (hx : u.ψ.val ≠ 0) (h : One.Acts u q)
    (hl : Contact u q.volume l κ) (hm : Contact u q.volume m κ)
    (ha : Matched l m u) (hk : κ ≠ 0)
    (hs : Spatial u l m q.A (q.D l m) β)
    (hi : Integrable (fun z => shiftCost q l m z * ρ u.ψ.val z) μ)
    (i : Fin 3) : l * chart.d i m - m * chart.d i l = 0 := by
  have hr : One.Readout u q.A := ⟨fun p x => by
      simpa only [One.evalCap,q.value] using h p x,
    fun z p => by simpa using q.cs z p⟩
  exact parallel hx (Eventually.of_forall fun z _ =>
    Eventually.of_forall fun y => (g_positive (q.metricAt z) (Cap.loc y)).ne')
    hr hl hm ha hk hs (order_of_flow (Eventually.of_forall (metric_flow q l m)) hi) i

#print axioms order_of_flow
#print axioms metric_flow
#print axioms actual

end ADM.LapseShell.First
