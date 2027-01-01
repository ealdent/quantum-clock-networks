import GravInsertionCoefficient

/-! # The exact cost of testing variance polynomials along independent field directions -/
noncomputable section
namespace ADM.Quantum.HalfFock.Insertion
open TorusSpace Polynomial Variance Moments
open scoped ComplexConjugate Topology InnerProductSpace
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 248000
set_option synthInstance.maxSize 2380

theorem square_norm (a : ℝ) (p : P) :
    (moment a (adj p * p)).re = ‖embed (rescale a p)‖^2 := by
  rw [moment_sq,Complex.ofReal_re]

theorem schwarz (a : ℝ) (c p : P) : ‖moment a (c*p)‖^2 ≤
    (moment a (adj c * c)).re * (moment a (adj p * p)).re := by
  have he : moment a (c*p) = ⟪embed (rescale a (adj c)),embed (rescale a p)⟫_ℂ := by
    rw [embed_inner,form_apply,rescale_adj,adj_adj,← map_mul,moment_apply]
  have hz : (moment a (adj c*c)).re = ‖embed (rescale a (adj c))‖^2 := by
    rw [← square_norm,adj_adj,mul_comm c]
  rw [he,hz,square_norm,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (norm_inner_le_norm _ _) 2

def residual (a : ℝ) (q : ℂ[X]) (i : ℕ) :=
  probeAt (Moments.axis i) q - lit (q.eval ((a:ℂ)^2))

def diagonal (a : ℝ) (q : ℂ[X]) :=
  moment a (adj (unitLift q) * unitLift q) -
    conj (q.eval ((a:ℂ)^2)) * q.eval ((a:ℂ)^2)

theorem residual_pair (a : ℝ) (q : ℂ[X]) (i j : ℕ) :
    moment a (adj (residual a q i) * residual a q j) =
      if i = j then diagonal a q else 0 := by
  have hu (k : ℕ) : moment a (probeAt (Moments.axis k) q) = q.eval ((a:ℂ)^2) := by
    rw [← poly_eval,poly_probe (axis_unit _)]
  let z := q.eval ((a:ℂ)^2)
  have e (x y : P) (hx : moment a x = z) (hy : moment a y = z) :
      moment a (adj (x-lit z) * (y-lit z)) = moment a (adj x * y) - conj z * z := by
    rw [map_sub,adj_lit,sub_mul,mul_sub,mul_comm _ (lit z),lit_mul,lit_mul,
      map_sub,map_sub,map_smul,map_smul,map_sub,moment_lit,moment_adj,hx,hy,smul_eq_mul,smul_eq_mul]
    ring
  rw [residual,residual,e _ _ (hu i) (hu j)]
  split
  · next h =>
    subst j
    rw [diagonal,← poly_eval,← poly_eval,adj_probeAt,poly_diagonal (axis_unit _)]
    have hd : adj (unitLift q) = unitLift (q.map (starRingEnd ℂ)) := by
      have hu' : probeAt 1 = unitLift := by
        apply monomial_ext
        intro k
        rw [probeAt_power,unitLift_power]
      rw [← hu',adj_probeAt]
    rw [hd]
  · next h =>
    have he : moment a (adj (probeAt (Moments.axis i) q) * probeAt (Moments.axis j) q) =
        conj z * z := by
      apply Eq.trans _ (congrArg₂ (· * ·) (congrArg (starRingEnd ℂ) (hu i)) (hu j))
      rw [← moment_adj,← poly_eval,← poly_eval,← poly_eval,adj_probeAt,
        poly_independent (axis_unit _) (axis_unit _) (axis_orth h),poly_probe (axis_unit _),
        poly_probe (axis_unit _),eval_mul]
    rw [he,sub_self]
#print axioms square_norm
#print axioms schwarz
#print axioms residual_pair
end ADM.Quantum.HalfFock.Insertion
