import TorusShearVacBound
import Mathlib.Analysis.Analytic.OfScalars

/-! # Exact range statement for the holomorphic vacuum germ of a torus shear -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

open TorusQuantum (kernel shearQ shearP wavePhase radial)
open ScaleTT (Frame)
variable {S : Finset Site} {c s r x y : ℝ}

variable (b : Frame) (ρ : Width)

open scoped ENNReal NNReal
open TorusQuantum (decode chartAt)

theorem kernel_analytic (u : TorusModuli.Chart S s c) {z : Phase (Mode S)}
    (h : Inside s u.t (decode b ρ S z)) : AnalyticAt ℝ (TorusQuantum.kernel b ρ u) z := by
  have hr : ContDiffAt ℝ ω (radial (S:=S)) z := by
    unfold radial
    simp only [Complex.normSq_apply]
    refine ContDiffAt.sum fun i _ => ?_
    have hr := (Complex.reCLM.comp (coord i)).contDiff.contDiffAt (x:=z) (n:=ω)
    have hi := (Complex.imCLM.comp (coord i)).contDiff.contDiffAt (x:=z) (n:=ω)
    exact (hr.mul hr).add (hi.mul hi)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (hr.exp.mul
    ((u.analytic_at h).contDiffAt.comp z (decode b ρ S).contDiff.contDiffAt))).analyticAt

variable (hc : c ≠ 0) (S : Finset Site) (r : ℝ)

theorem factorial_upper :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ n : ℕ, ‖amplitude b ρ hc S r n‖ ≤
      C * A^n * Real.sqrt (n.factorial:ℝ) := by
  let u := chartAt hc S r
  have h : Inside r u.t (decode b ρ S (origin r)) := by
    rw [TorusQuantum.decode_origin]
    exact u.near.self_of_nhds
  exact entry_bound (leg S) r (kernel_analytic b ρ u h)

def series : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ
    (fun n => amplitude b ρ hc S r n / (Real.sqrt (n.factorial:ℝ) : ℂ))

theorem series_term (z : ℂ) (n : ℕ) :
    series b ρ hc S r n (fun _ => z) = term b ρ hc S r z n := by
  rw [series,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,div_mul_eq_mul_div]
  rfl

theorem positive_radius : 0 < (series b ρ hc S r).radius := by
  obtain ⟨C,A,_,hA,h⟩ := factorial_upper b ρ hc S r
  let t : ℝ≥0 := ⟨A⁻¹,by positivity⟩
  have ht : 0 < t := show (0:ℝ) < A⁻¹ from inv_pos.mpr hA
  apply lt_of_lt_of_le (ENNReal.coe_pos.mpr ht)
  apply FormalMultilinearSeries.le_radius_of_bound _ C
  intro n
  have hn : 0 < Real.sqrt (n.factorial:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos n)
  rw [series,FormalMultilinearSeries.ofScalars_norm,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hn,show (t:ℝ) = A⁻¹ by rfl,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    div_le_iff₀ hn]
  exact h n

theorem series_sum {z : ℂ} (hz : ENNReal.ofReal ‖z‖ < (series b ρ hc S r).radius) :
    HasSum (term b ρ hc S r z) ((series b ρ hc S r).sum z) := by
  have he : z ∈ EMetric.ball 0 (series b ρ hc S r).radius := by
    rwa [EMetric.mem_ball,edist_dist,dist_zero_right]
  exact ((series b ρ hc S r).hasSum he).congr_fun fun n => (series_term b ρ hc S r z n).symm

theorem radius_le :
    (series b ρ hc S r).radius ≤ ENNReal.ofReal (turn b ρ) := by
  by_contra! h
  obtain ⟨t,ht,hT⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have h₁ : turn b ρ < ‖((t:ℝ):ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg t)]
    rw [← ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (turn_pos b ρ).le] at ht
    exact ht
  have h₂ : ENNReal.ofReal ‖((t:ℝ):ℂ)‖ < (series b ρ hc S r).radius := by
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg t),ENNReal.ofReal_coe_nnreal]
  exact outside b ρ hc S r h₁ (series_sum b ρ hc S r h₂).summable.tendsto_atTop_zero

theorem series_germ : HasFPowerSeriesOnBall (series b ρ hc S r).sum (series b ρ hc S r)
    0 (series b ρ hc S r).radius :=
  (series b ρ hc S r).hasFPowerSeriesOnBall (positive_radius b ρ hc S r)

#print axioms kernel_analytic
#print axioms factorial_upper
#print axioms positive_radius
#print axioms series_sum
#print axioms radius_le
#print axioms series_germ

end ADM.Quantum.TorusShearVac
