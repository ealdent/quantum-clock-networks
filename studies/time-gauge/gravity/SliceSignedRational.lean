import SliceSignedRationalJ
import SliceSignedRationalH
import SliceSignedRationalSeries

/-! # Averaged rational series on the full open unit interval -/
noncomputable section
namespace ADM.Slice.Signed
open Filter Set Endpoint
open scoped Topology
set_option maxHeartbeats 700000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  {m : Mean Ω} {a b h : C(Ω,ℝ)}

namespace Peak
variable (p : Peak m a) {t : ℝ}
include p

theorem numerator_series (hb : ∀ ξ, 0 < b ξ) (hl : ∀ ξ, b ξ < a ξ)
    (U V W : C(Ω,ℝ)) (ht : |t| < 1) (X : C(Ω,ℝ))
    (he : ∀ ξ, X ξ = (U ξ + V ξ*t + W ξ*t^2) / q (a ξ) (b ξ) t) :
    HasSum (fun n => t^n • numeratorCoeff a b U V W n) X := by
  have hq : ∀ ξ, 0 < q (a ξ) (b ξ) t := fun ξ => Series.q_pos (hb ξ) (hl ξ)
    ((mul_le_of_le_one_right (abs_nonneg t) (p.le ξ)).trans_lt ht)
  have hc : Continuous (fun ξ => q (a ξ) (b ξ) t) := by unfold q; fun_prop
  let R : C(Ω,ℝ) := ⟨fun ξ => 1 / q (a ξ) (b ξ) t,
    continuous_const.div hc (fun ξ => (hq ξ).ne')⟩
  have hs := p.linear_series hb hl ht R (fun _ => rfl)
  have hd := Rational.delay_sum hs
  have hdd := Rational.delay_sum hd
  have hX : U*R + V*(t • R) + W*(t • t • R) = X := by
    ext ξ
    simp only [he,ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
      smul_eq_mul,R,ContinuousMap.coe_mk]
    ring
  have hY := ((hs.mul_left U).add (hd.mul_left V)).add (hdd.mul_left W)
  rw [hX] at hY
  simpa only [numeratorCoeff,mul_smul_comm,smul_add] using hY

/-- These summations do not require positivity of the numerator. -/
theorem J_sum (hb : ∀ ξ, 0 < b ξ) (hl : ∀ ξ, b ξ < a ξ)
    (h : C(Ω,ℝ)) (ht : |t| < 1) (X : C(Ω,ℝ))
    (he : ∀ ξ, X ξ = h ξ / (q (a ξ) (b ξ) t)^2) :
    HasSum (fun n => J m a b h n * t^n) (m.avg X) ∧
      Summable (fun n => |J m a b h n * t^n|) :=
  Rational.avg_sum m (p.square_series hb hl h ht X he)

theorem H_sum (hb : ∀ ξ, 0 < b ξ) (hl : ∀ ξ, b ξ < a ξ)
    (U V W : C(Ω,ℝ)) (ht : |t| < 1) (X : C(Ω,ℝ))
    (he : ∀ ξ, X ξ = (U ξ + V ξ*t + W ξ*t^2) / q (a ξ) (b ξ) t) :
    HasSum (fun n => H m a b U V W n * t^n) (m.avg X) ∧
      Summable (fun n => |H m a b U V W n * t^n|) :=
  Rational.avg_sum m (p.numerator_series hb hl U V W ht X he)

end Peak
#print axioms Peak.numerator_series
#print axioms Peak.J_sum
#print axioms Peak.H_sum
#print axioms Peak.J_ratio
#print axioms Peak.H_small
end ADM.Slice.Signed
