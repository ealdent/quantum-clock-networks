import SliceBinaryGenSymbol
import SliceFiberEinstein

/-! # A regular conformal family with a visible binary commutator defect -/
noncomputable section
namespace ADM.Slice.Sample.Binary
open Filter Set Pair
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Finset X} {x : X} {A : Surface} {f : Frame} {z : Jet}

/-- A constant conformal rescaling at each history value. The common
immersion patch and the time orientation are preserved. -/
def scaled (f : Frame) (a : ℝ) : Frame where
  dom := f.dom
  isOpen := f.isOpen
  g p := ((1+a^2)^2)⁻¹ • f.g p
  n j := (1+a^2) • f.n j
  up j := ((1+a^2)^2) • f.up j
  smooth := contDiffOn_const.smul f.smooth
  smoothUp := contDiffOn_const.smul f.smoothUp
  sym j hj v w := by simp only [ContinuousLinearMap.smul_apply,f.sym j hj v w]
  unit j hj := by
    simp only [ContinuousLinearMap.smul_apply,map_smul,f.unit j hj,smul_eq_mul]
    field_simp
  orth j hj y := by
    simp only [ContinuousLinearMap.smul_apply,map_smul,f.orth j hj,smul_zero]
  pos j hj y hy := by
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
    exact mul_pos (by positivity) (f.pos j hj y hy)
  raise j hj l y := by
    simp only [ContinuousLinearMap.smul_apply,map_smul,f.raise j hj,smul_eq_mul]
    field_simp

def conformal (f : Frame) : Direct.Bundle where
  F := scaled f
  K := Icc (-1) 1
  p := Fiber.clipped 1
  hp := Fiber.clipped_continuous 1
  inside := Fiber.clipped_mem zero_le_one
  compact := isCompact_Icc
  opens := f.isOpen.preimage continuous_snd
  smooth := by
    have hc : ContDiff ℝ ∞ (fun p : ℝ × Jet => 1 + p.1^2) := by fun_prop
    exact hc.contDiffOn.smul (f.smooth.comp contDiff_snd.contDiffOn (fun _ h => h))

theorem conformal_good (hg : Good f S A) : Good (conformal f).patch S A := by
  intro y hy
  filter_upwards [hg y hy] with t ht
  exact ⟨ht.1,fun _ _ => ht.2⟩

def ends : Bool → ℝ
  | false => 0
  | true => 1

theorem conformal_response (hz : z ∈ f.dom) (l : Cov) :
    response ((conformal f).chart (ends false)) ((conformal f).chart (ends true)) z l =
      f.up z l := by
  have h₀ : Fiber.clipped 1 0 = 0 := Fiber.clipped_eq (by norm_num)
  have h₁ : Fiber.clipped 1 1 = 1 := Fiber.clipped_eq (by norm_num)
  change response (scaled f (Fiber.clipped 1 0)) (scaled f (Fiber.clipped 1 1)) z l = _
  rw [h₀,h₁]
  simp only [response,ratio,scaled,ContinuousLinearMap.smul_apply,map_smul,
    f.unit z hz,smul_eq_mul]
  module

/-- The coordinate covector is chosen by the original spatial metric.
There is no unknown prefactor from the lapse normalization. -/
theorem conformal_anomaly (Q : Op E) (h : ℝ) (hg : Good f S A) (hx : x ∈ S)
    {M : X → ℝ} (hm : Regular S ℝ M) (u : X) (hu : fderiv ℝ M x u = 1) (ψ : E) :
    (anomaly (conformal f) Q ends h (regular_one S) (regular_zero S)
      hm (regular_zero S)
      (probe (conformal f).patch A hx (f.g (A x) ((jet A x).2 u)) ψ)).val A =
    -((h:ℂ)^2 • (Q-Q*Q) ψ) := by
  rw [anomaly_probe _ _ _ _ (conformal_good hg) hx,conformal_response (hg.mem hx)]
  have he : f.g (A x) ((jet A x).2 u) ((jet A x).2 (f.up (jet A x) (fderiv ℝ M x))) = 1 := by
    exact (f.sym (jet A x) (hg.mem hx) _ _).trans ((f.raise (jet A x) (hg.mem hx) (fderiv ℝ M x) u).trans hu)
  rw [he,Complex.ofReal_one,one_smul]

#print axioms scaled
#print axioms conformal
#print axioms conformal_response
#print axioms conformal_anomaly
end ADM.Slice.Sample.Binary
