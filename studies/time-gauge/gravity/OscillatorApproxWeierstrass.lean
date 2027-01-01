import OscillatorApproxTracks
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # Uniform first-order polynomial approximation on a positive band -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


open Polynomial

structure Band where
  lo : ℝ
  hi : ℝ
  positive : 0 < lo
  ordered : lo ≤ hi

abbrev Band.interval (K : Band) := Set.Icc K.lo K.hi

private theorem primitive (p : ℝ[X]) : ∃ q : ℝ[X], derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := hq
    exact ⟨a+b,map_add _ _ _⟩
  | monomial n a =>
    refine ⟨monomial (n+1) (a/((n:ℝ)+1)),?_⟩
    rw [derivative_monomial_succ,div_mul_cancel₀ _ (by positivity)]

theorem first_order (K : Band) (f g : ℝ → ℝ)
    (h : ∀ x ∈ K.interval, HasDerivAt f (g x) x) (hg : ContinuousOn g K.interval)
    (ε : ℝ) (he : 0 < ε) :
    ∃ p : ℝ[X], ∀ x ∈ K.interval, |p.eval x - f x| < ε ∧
      |(derivative p).eval x - g x| < ε := by
  let M := K.hi - K.lo + 1
  have hlo := K.ordered
  have hm : 0 < M := by unfold M; linarith
  let δ := ε/M
  have hd : 0 < δ := by unfold δ; positivity
  have dl : δ ≤ ε := by
    unfold δ
    apply (div_le_iff₀ hm).mpr
    exact le_mul_of_one_le_right he.le (by unfold M; linarith)
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn K.lo K.hi g hg δ hd
  obtain ⟨r,hr⟩ := primitive q
  let p := r + Polynomial.C (f K.lo - r.eval K.lo)
  have e : derivative p = q := by simp only [p,map_add,derivative_C,add_zero,hr]
  have z : p.eval K.lo - f K.lo = 0 := by
    simp only [p,Polynomial.eval_add,Polynomial.eval_C]
    ring
  refine ⟨p,fun x hx => ⟨?_,by rw [e]; exact (hq x hx).trans_le dl⟩⟩
  have b : ‖(p.eval x - f x) - (p.eval K.lo - f K.lo)‖ ≤ δ * ‖x-K.lo‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => p.eval s - f s) (f' := fun s => q.eval s - g s)
      (fun s hs => ?_) (fun s hs => ?_) (convex_Icc K.lo K.hi)
      (Set.left_mem_Icc.mpr hlo) hx
    · rw [←e]
      exact ((p.hasDerivAt s).sub (h s hs)).hasDerivWithinAt
    · exact (hq s hs).le
  rw [z,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.1)] at b
  calc
    _ ≤ δ * (x-K.lo) := b
    _ < δ * M := mul_lt_mul_of_pos_left (by unfold M; linarith [hx.2]) hd
    _ = ε := div_mul_cancel₀ _ hm.ne'

/-- The resulting sequence depends on the band and scalar function only. -/
structure Scalar (K : Band) (f g : ℝ → ℝ) where
  poly : ℕ → ℝ[X]
  close : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K.interval,
    |(poly n).eval x - f x| < ε ∧ |(derivative (poly n)).eval x - g x| < ε
  hc : ContinuousOn f K.interval
  hd : ContinuousOn g K.interval

def scalar (K : Band) (f g : ℝ → ℝ)
    (h : ∀ x ∈ K.interval, HasDerivAt f (g x) x) (hg : ContinuousOn g K.interval) :
    Scalar K f g := by
  choose p hp using fun n : ℕ => first_order K f g h hg (1/((n:ℝ)+1)) (by positivity)
  refine ⟨p,?_,fun x hx => (h x hx).continuousAt.continuousWithinAt,hg⟩
  intro ε he
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)]
    with n hn x hx
  exact ⟨(hp n x hx).1.trans hn,(hp n x hx).2.trans hn⟩

#print axioms first_order
#print axioms scalar
end ADM.Quantum.HalfFock.Oscillator.Approx
