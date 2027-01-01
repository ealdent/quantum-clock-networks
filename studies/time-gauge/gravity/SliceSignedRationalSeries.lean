import SliceSignedRationalBase

/-! # Absolutely convergent single- and double-pole scalar series -/
noncomputable section
namespace ADM.Slice.Signed
open Filter Set Endpoint
open scoped Topology
set_option maxHeartbeats 700000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  {m : Mean Ω} {a b h : C(Ω,ℝ)}

namespace Rational
variable {x y t : ℝ}

theorem lin_sum (hx : |x*t| < 1) (hy : |y*t| < 1) :
    HasSum (fun n => lin x y n * t^n) (1/q x y t) := by
  simpa only [lin,q,one_div,mul_inv,one_mul] using
    Series.convolution 1 (Series.scaled_geom hx) (Series.scaled_geom hy)

theorem sq_sum (hx : |x*t| < 1) (hy : |y*t| < 1) :
    HasSum (fun n => sq x y n * t^n) (1/(q x y t)^2) := by
  simpa only [sq,one_div,one_mul,pow_two,mul_inv] using
    Series.convolution 1 (lin_sum hx hy) (lin_sum hx hy)

theorem lin_bounds (hx : 0 ≤ x) (h₁ : x ≤ 1) (hy : 0 ≤ y) (h₂ : y ≤ 1) (n : ℕ) :
    0 ≤ lin x y n ∧ lin x y n ≤ lin 1 1 n := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => by positivity
  · exact Finset.sum_le_sum fun _ _ => mul_le_mul (pow_le_pow_left₀ hx h₁ _)
      (pow_le_pow_left₀ hy h₂ _) (by positivity) (by positivity)

theorem sq_bounds (hx : 0 ≤ x) (h₁ : x ≤ 1) (hy : 0 ≤ y) (h₂ : y ≤ 1) (n : ℕ) :
    0 ≤ sq x y n ∧ sq x y n ≤ sq 1 1 n := by
  have he := lin_bounds hx h₁ hy h₂
  constructor
  · exact Finset.sum_nonneg fun _ _ => mul_nonneg (he _).1 (he _).1
  · exact Finset.sum_le_sum fun _ _ => mul_le_mul (he _).2 (he _).2 (he _).1
      ((he _).1.trans (he _).2)

omit [CompactSpace Ω] in
theorem delay_sum {f : ℕ → C(Ω,ℝ)} {Y : C(Ω,ℝ)}
    (hf : HasSum (fun n => t^n • f n) Y) :
    HasSum (fun n => t^n • delay f n) (t • Y) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,delay,smul_zero,sub_zero]
  simpa only [smul_smul,pow_succ',delay] using hf.const_smul t

theorem avg_sum {f : ℕ → C(Ω,ℝ)} {X : C(Ω,ℝ)}
    (m : Mean Ω) (hf : HasSum (fun n => t^n • f n) X) :
    HasSum (fun n => m.avg (f n) * t^n) (m.avg X) ∧
      Summable (fun n => |m.avg (f n) * t^n|) := by
  have ht : HasSum (fun n => m.avg (f n) * t^n) (m.avg X) := by
    simpa only [map_smul,smul_eq_mul,mul_comm] using m.avg.hasSum hf
  exact ⟨ht,ht.summable.abs⟩

end Rational

namespace Peak
variable (p : Peak m a) {t : ℝ}
include p

theorem factors (hb : ∀ ξ, 0 < b ξ) (hl : ∀ ξ, b ξ < a ξ)
    (ht : |t| < 1) (ξ : Ω) : |a ξ*t| < 1 ∧ |b ξ*t| < 1 :=
  Series.factors (hb ξ) (hl ξ)
    ((mul_le_of_le_one_right (abs_nonneg t) (p.le ξ)).trans_lt ht)

theorem linear_series (hb : ∀ ξ, 0 < b ξ) (hl : ∀ ξ, b ξ < a ξ)
    (ht : |t| < 1) (X : C(Ω,ℝ)) (he : ∀ ξ, X ξ = 1 / q (a ξ) (b ξ) t) :
    HasSum (fun n => t^n • linearCoeff a b n) X := by
  have hh : |1*t| < 1 := by simpa using ht
  apply Band.weighted_sum (R:=1) (B:=fun ξ => Rational.lin (a ξ) (b ξ))
    (V:=fun ξ => 1 / q (a ξ) (b ξ) t) (Rational.lin_sum hh hh).summable
  · intro ξ n
    obtain ⟨hn,hb'⟩ := Rational.lin_bounds (p.pos ξ).le (p.le ξ) (hb ξ).le
      ((hl ξ).le.trans (p.le ξ)) n
    exact (abs_of_nonneg hn).trans_le (hb'.trans (le_abs_self _))
  · intro ξ
    exact Rational.lin_sum (p.factors hb hl ht ξ).1 (p.factors hb hl ht ξ).2
  · intro n ξ
    rw [linearCoeff_apply,ContinuousMap.one_apply,one_mul]
  · intro ξ
    rw [he,ContinuousMap.one_apply,one_mul]

theorem square_series (hb : ∀ ξ, 0 < b ξ) (hl : ∀ ξ, b ξ < a ξ)
    (h : C(Ω,ℝ)) (ht : |t| < 1) (X : C(Ω,ℝ))
    (he : ∀ ξ, X ξ = h ξ / (q (a ξ) (b ξ) t)^2) :
    HasSum (fun n => t^n • (h * squareCoeff a b n)) X := by
  have hh : |1*t| < 1 := by simpa using ht
  apply Band.weighted_sum (R:=h) (B:=fun ξ => Rational.sq (a ξ) (b ξ))
    (V:=fun ξ => 1 / (q (a ξ) (b ξ) t)^2) (Rational.sq_sum hh hh).summable
  · intro ξ n
    obtain ⟨hn,hb'⟩ := Rational.sq_bounds (p.pos ξ).le (p.le ξ) (hb ξ).le
      ((hl ξ).le.trans (p.le ξ)) n
    exact (abs_of_nonneg hn).trans_le (hb'.trans (le_abs_self _))
  · intro ξ
    exact Rational.sq_sum (p.factors hb hl ht ξ).1 (p.factors hb hl ht ξ).2
  · intro n ξ
    rw [ContinuousMap.mul_apply,squareCoeff_apply]
  · intro ξ
    rw [he,mul_one_div]

end Peak
#print axioms Rational.delay_sum
#print axioms Peak.linear_series
#print axioms Peak.square_series
end ADM.Slice.Signed
