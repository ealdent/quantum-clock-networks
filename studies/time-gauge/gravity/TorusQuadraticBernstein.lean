import TorusQuadraticBernsteinDynamics
import TorusQuadraticBernsteinForm
import TorusQuadraticBernsteinScalar
import TorusQuadraticBernsteinError

/-! # Uniform control of the calibrated bounded operation -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Bernstein
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open Pair
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c a C ε : ℝ} {u : Atlas s c} {A : Finset Site} {T P : End} {n : ℕ} {y : ℝ}

variable {δ : ℝ}

/-- An estimate at any given modulus of continuity. Data within δ of the
target signal incur error at most ε. Farther data need only a common cap. -/
theorem modulus_error {d : Fin (n+1) → ℝ} (hy : |y| ≤ 1) (hn : 0 < n)
    (he : 0 ≤ ε) (hd : 0 < δ) (hC : 0 ≤ C) (hcap : ∀ k, d k ≤ C)
    (hnear : ∀ k, |node n k - y| < δ → d k ≤ ε) :
    ∑ k, weight n y k * d k ≤ ε + (C/δ^2)/n := by
  refine weighted_error hy hn (by positivity) fun k => ?_
  rcases lt_or_ge |node n k - y| δ with hl|hl
  · exact (hnear k hl).trans (le_add_of_nonneg_right (by positivity))
  have hs : δ^2 ≤ (node n k - y)^2 :=
    (pow_le_pow_left₀ hd.le hl 2).trans_eq (sq_abs _)
  refine (hcap k).trans (le_add_of_nonneg_of_le he ?_)
  exact (div_mul_cancel₀ C (pow_ne_zero 2 hd.ne')).symm.le.trans
    (mul_le_mul_of_nonneg_left hs (by positivity))

theorem vector_error {v : Fin (n+1) → ↥neutral} {z : ↥neutral}
    (hy : |y| ≤ 1) (hn : 0 < n) (he : 0 ≤ ε) (hd : 0 < δ)
    (hC : 0 ≤ C) (hcap : ∀ k, ‖v k-z‖ ≤ C)
    (hnear : ∀ k, |node n k-y| < δ → ‖v k-z‖ ≤ ε) :
    ‖∑ k, (weight n y k : ℂ) • v k - z‖ ≤ ε + (C/δ^2)/n := by
  have h : ∑ k, (weight n y k : ℂ) • z = z := by
    rw [← Finset.sum_smul,← Complex.ofReal_sum,weight_sum,Complex.ofReal_one,one_smul]
  have ht : ∑ k, (weight n y k : ℂ) • v k - z =
      ∑ k, (weight n y k : ℂ) • (v k-z) := by
    simp only [smul_sub,Finset.sum_sub_distrib,h]
  rw [ht]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg hy n _)]
  exact modulus_error (d:=fun k => ‖v k-z‖) hy hn he hd hC hcap hnear

/-- The residual cost depends on the degree, not the signal, the clock,
the target operations, or the input state. The degree may be chosen first. -/
theorem blend_estimate {P : Fin (n+1) → End} (hc : ‖T‖ ≤ 1)
    (hp : ∀ k, ‖P k‖ ≤ 1) (hcomm : ∀ k, Commute (P k) T)
    (hy : |y| ≤ 1) (hn : 0 < n) (he : 0 ≤ ε) (hd : 0 < δ)
    {x z : ↥neutral} (hC : 0 ≤ C) (hcap : ∀ k, ‖P k x-z‖ ≤ C)
    (hnear : ∀ k, |node n k-y| < δ → ‖P k x-z‖ ≤ ε) :
    ‖blend T n P x - z‖ ≤ cost n * ‖T x - (y:ℂ) • x‖ + (ε + (C/δ^2)/n) := by
  have h := dist_triangle (blend T n P x) (∑ k, (weight n y k : ℂ) • P k x) z
  simp only [dist_eq_norm] at h
  exact h.trans (add_le_add (blend_error hc hp hcomm hy x)
    (vector_error (v:=fun k => P k x) hy hn he hd hC hcap hnear))

theorem blend_sa {P : Fin (n+1) → End} (ha : IsSelfAdjoint T)
    (hs : ∀ k, IsSelfAdjoint (P k)) (hcomm : ∀ k, Commute (P k) T) :
    IsSelfAdjoint (blend T n P) := by
  unfold IsSelfAdjoint blend
  erw [star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  erw [star_mul,(hs k).star_eq,(W_sa ha n k).star_eq,(W_commute (hcomm k) n k).eq]

#print axioms modulus_error
#print axioms vector_error
#print axioms blend_estimate
#print axioms blend_sa

end ADM.Quantum.Osgood.Quadratic.Bernstein
