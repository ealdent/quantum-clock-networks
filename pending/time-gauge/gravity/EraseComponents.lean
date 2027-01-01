import EraseFields

/-! # Pointwise step fields for the trace and both volume weights -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2048

namespace Erase

open Conformal

def base (j : J) : L := pack (metric.q,0) j

theorem field_eq (f : L) (j : J) : Conformal.field f j = 2 * f * base j := by
  rcases j with _ | ⟨i,k⟩
  · exact (mul_zero _).symm
  · rfl

theorem Z_base (f : L) (j : J) : Z f (base j) = 2 * f * base j := by
  rcases j with _ | ⟨i,k⟩
  · exact (map_zero (Z f)).trans (mul_zero _).symm
  · exact Z_q f i k

theorem velocity_base (z : Q) (a : L) (j : J)
    (hn : step a z none = 0) :
    region.velocity z (base j) (step a z) = step a z j := by
  rcases j with _ | ⟨i,k⟩
  · rw [hn]
    simpa only [map_zero] using region.velocity_const z (step a z) 0
  · exact velocity_X z a i k

theorem X_square (j : J) :
    X squareDensity j = constR L (-1/2) * (metric.v * base j) := by
  apply region.extForm
  intro z
  rw [read_X,stepL]
  rcases j with _ | ⟨i,k⟩
  · simp only [base,pack,mul_zero,map_zero]
  · change ((-1/4:ℝ) • (2 * (g z).v)) * (g z).q i k =
      region.read z (constR L (-1/2) * (metric.v * metric.q i k))
    apply eval_ext
    intro x
    simp only [constR,map_mul,map_smul,map_ofNat,AlgHom.commutes,read_v,read_q,smul_eq_mul,
      Algebra.algebraMap_self, RingHom.id_apply]
    ring

theorem X_volume (j : J) :
    X metric.v j = constR L (-1/4) * base j := by
  apply region.extForm
  intro z
  rw [read_X,stepV]
  rcases j with _ | ⟨i,k⟩
  · simp only [base,pack,mul_zero,map_zero]
  · change ((-1/4:ℝ) • (1:R)) * (g z).q i k =
      region.read z (constR L (-1/4) * metric.q i k)
    rw [map_mul (region.read z),read_q,Algebra.smul_def,mul_one]
    exact congrArg (· * (g z).q i k) ((region.read z).commutes _).symm

theorem X_recip (j : J) :
    X metric.w j = constR L (1/4) * (metric.w ^ 2 * base j) := by
  apply region.extForm
  intro z
  rw [read_X,stepW]
  rcases j with _ | ⟨i,k⟩
  · simp only [base,pack,mul_zero,map_zero]
  · change ((-1/4:ℝ) • (-((g z).w)^2)) * (g z).q i k =
      region.read z (constR L (1/4) * (metric.w ^ 2 * metric.q i k))
    simp only [map_mul (region.read z),map_pow,read_w,read_q,Algebra.smul_def,constR,
      AlgHom.commutes,neg_div,map_neg]
    ring

theorem X_trace (i j : I) :
    X metricTrace (some (i,j)) =
      metric.w * ((∑ k, metric.q i k * metric.q j k) -
        (half L * metricTrace) * metric.q i j) := by
  apply region.extForm
  intro z
  rw [read_X,stepT]
  change (traceDir z).1 i j = _
  have sub (a b : L) : region.read z (a-b) = region.read z a - region.read z b := by
    rw [eq_sub_iff_add_eq,← map_add,show a-b+b = a by ring]
  simp only [traceDir,Symbol.A_eq,Symbol.K,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    map_mul,sub,map_sum,read_q,read_w,read_metricTrace,one_mul,half,AlgHom.commutes]
  simp [both,delta]

theorem X_trace_zero : X metricTrace none = 0 := by
  apply region.extForm
  intro z
  rw [read_X,stepT,map_zero]
  change (traceDir z).2 = 0
  rw [traceDir,Symbol.A_eq]
  exact mul_zero _

theorem X_ratio (j : J) :
    X (metricTrace * metric.w) j = metricTrace *
      (constR L (1/4) * (metric.w ^ 2 * base j)) + metric.w * X metricTrace j := by
  rw [X_mul ultra_trace Half.reciprocal_density.ultra,X_recip]

theorem X_product (j : J) :
    X (metric.v * metricTrace) j = metric.v * X metricTrace j +
      metricTrace * (constR L (-1/4) * base j) := by
  rw [X_mul Half.volume_density.ultra ultra_trace,X_volume]

#print axioms X_square
#print axioms X_trace
#print axioms X_product
#print axioms X_ratio
end Erase
end ADM.Quantum.NormalField
