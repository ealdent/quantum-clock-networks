import TensorCubicRadius

/-! # An invariant binary survival probability that is smooth but not analytic -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

open Wick
open scoped ComplexConjugate

namespace Drive
variable (h : Drive s t c f) (e : Catalog) (u : ℝ)

open Binary
def overlap (a : ℝ) := ⟪Torus.state e c u,h.preparation e u a⟫_ℂ
def survival (a : ℝ) := prob (Binary.project (Torus.state e c u)) (h.preparation e u a)

theorem overlap_real (a : ℝ) : ((h.overlap e u a).re:ℂ) = h.overlap e u a := by
  apply Complex.conj_eq_iff_re.mp
  have hs := Wick.parity_state e c u
  have he := (h.extend e u).evolve_parity a (Torus.state e c u)
  rw [hs] at he
  rw [overlap,preparation,flow,inner_conj_symm,LinearIsometryEquiv.inner_map_eq_flip,
    ← ParityCayley.Data.evolve_neg,neg_neg,he]
  simpa only [hs] using (Wick.parity e c u).inner_map_map (Torus.state e c u)
    ((h.extend e u).evolve (-a) (Torus.state e c u))

theorem overlap_one : h.overlap e u 0 = 1 := by
  rw [overlap,preparation,h.flow_zero]
  exact self_eq (Torus.unit e c u)

theorem overlap_smooth : ContDiff ℝ ∞ (h.overlap e u) :=
  ((innerSL ℂ (Torus.state e c u)).restrictScalars ℝ).contDiff.comp (h.smooth e u)

theorem probability : h.survival e u = fun a => (h.overlap e u a).re ^ 2 := by
  funext a
  rw [survival,project_prob,Torus.unit,one_pow,div_one]
  change ‖h.overlap e u a‖^2 = _
  calc
    _ = ‖((h.overlap e u a).re:ℂ)‖^2 := by rw [h.overlap_real]
    _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem survival_smooth : ContDiff ℝ ∞ (h.survival e u) := by
  rw [h.probability]
  exact (Complex.reCLM.contDiff.comp (h.overlap_smooth e u)).pow 2

theorem survival_not_analytic (ha : ∃ x ∈ Ioo s t, f x ≠ 0) :
    ¬AnalyticAt ℝ (h.survival e u) 0 := by
  intro ho
  apply h.overlap_not_analytic e u ha
  have hp : 0 < h.survival e u 0 := by rw [h.probability]; simp [h.overlap_one]
  have he := (((ho.log hp).mul (analyticAt_const (v := (1/2:ℝ)))).rexp)
  apply ((Complex.ofRealCLM.analyticAt _).comp he).congr
  have hx : ∀ᶠ a in 𝓝 (0:ℝ), 0 < (h.overlap e u a).re :=
    (Complex.continuous_re.comp (h.overlap_smooth e u).continuous).continuousAt
      (lt_mem_nhds (show 0 < (h.overlap e u 0).re by simp [h.overlap_one]))
  filter_upwards [hx] with a hi
  change (Real.exp (Real.log (h.survival e u a) * (1/2:ℝ)):ℂ) = h.overlap e u a
  rw [h.probability]
  dsimp only
  rw [Real.log_pow,show (↑(2:ℕ):ℝ) * Real.log (h.overlap e u a).re * (1/2:ℝ) =
    Real.log (h.overlap e u a).re by push_cast; ring,Real.exp_log hi,h.overlap_real]

#print axioms overlap_real
#print axioms survival_smooth
#print axioms survival_not_analytic

end Drive

end Window

end ADM.Quantum.HJ.TensorCubic
