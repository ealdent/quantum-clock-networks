import SliceContinuousMonotone
import SliceContinuousCubic

/-! # A single tilted bracket makes the normal speed sharp -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace ContinuousMeter
open Pair
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] (D : Readout Ω E)
  {f g : C(Ω,ℝ)} {a b L ε : ℝ}

/-- Secant slopes of the single-tilt calibration. The constant is loose
to keep it uniform over the entire closed spectral interval. -/
theorem secant {x y a : ℝ} (ha : 0 < a) (hx : x ∈ Icc a 1) (hy : y ∈ Icc a 1) :
    ∃ q ∈ Icc (1:ℝ) (3/a^6), (x^2-1)/x^3 - (y^2-1)/y^3 = q * (x-y) := by
  have hxp := ha.trans_le hx.1
  have hyp := ha.trans_le hy.1
  have hp := mul_pos hxp hyp
  have hl : a^2 ≤ x*y := by rw [sq]; exact mul_le_mul hx.1 hy.1 ha.le hxp.le
  have hu : x*y ≤ 1 := mul_le_one₀ hx.2 hyp.le hy.2
  let q := (x^2+x*y+y^2-(x*y)^2)/(x*y)^3
  refine ⟨q,⟨?_,?_⟩,?_⟩
  · apply (le_div_iff₀ (pow_pos hp 3)).mpr
    have hs := mul_le_of_le_one_right hp.le hu
    have hc := mul_le_of_le_one_right (sq_nonneg (x*y)) hu
    nlinarith only [hs,hc,sq_nonneg (x-y),hp]
  · have hu' : x^2+x*y+y^2-(x*y)^2 ≤ 3 := by
      have h₁ : x^2 ≤ 1 := pow_le_one₀ hxp.le hx.2
      have h₂ : y^2 ≤ 1 := pow_le_one₀ hyp.le hy.2
      linarith [sq_nonneg (x*y)]
    exact div_le_div₀ (by norm_num) hu' (by positivity) (by
      rw [show a^6=(a^2)^3 by ring]
      exact pow_le_pow_left₀ (sq_nonneg a) hl 3)
  · unfold q
    field_simp
    ring

variable (r : Tilt Ω)

omit [CompactSpace Ω] in
theorem Tilt.tracks : Tracks r.f r.g r.a 1 (3/r.a^6) := by
  intro t ht
  refine ⟨(t^2-1)/t^3,?_⟩
  intro ξ
  obtain ⟨q,hq,he⟩ := secant r.ha (r.range ξ) ht
  rw [r.curve,he,mul_left_comm (r.f ξ-t) q,← sq,mul_pow]
  exact ⟨le_mul_of_one_le_left (sq_nonneg _) hq.1,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hq.1) hq.2 2) (sq_nonneg _)⟩

theorem Readout.sharp_speed (ha : r.a ≤ 1) (he : D.avg (r.f*r.g) = D.avg r.f * D.avg r.g) :
    D.avg (r.f*r.f) = D.avg r.f * D.avg r.f :=
  (D.single_pair ha r.range r.tracks he _).1
#print axioms secant
#print axioms Tilt.tracks
#print axioms Readout.sharp_speed

end ContinuousMeter

end ADM.Slice
