import GravInsertionMask
import GravInsertionIntegral

/-! # A necessary integrated incoming norm bound on any finite experiment -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
open Weight
open HalfFock (P)
open HalfFock.Variance (poly moment)
open HalfFock.Insertion (cost probeSum probeSum_poly diagonal diagonal_nonneg)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

variable (u : Interaction) (r : Critical u)

/-- Mean squared norm before the Gaussian average. This differs from
the norm squared of the physical packet, which averages first. -/
def budget (b : Test u) : ℝ :=
  (⟪J 1,packet u r (OrderTest.square b)⟫_ℂ).re

def sample (q : ℂ[X]) (n : ℕ) : Test u := scalarSection u (probeSum q n)

theorem sample_class (q : ℂ[X]) (n : ℕ) :
    universal u r (sample u q n) = (n:ℂ) • (C q : Bivariate) := by
  rw [sample,universal_scalar,probeSum_poly]
  apply Polynomial.ext
  intro j
  rw [coeff_C,coeff_smul,coeff_C]
  split <;> simp

def difference (q : ℂ[X]) (n : ℕ) (x y : Space) :=
  (suppress q).act x - (n:ℂ) • (attenuate q).act y

theorem difference_ae (q : ℂ[X]) (n : ℕ) (x y : Space) :
    ∀ᵐ t ∂μ, ∀ᵐ w ∂μ,
      difference q n x y t w =
      weight q t * (x t w - (n:ℂ)*reading q t * y t w) := by
  unfold difference
  filter_upwards [Lp.coeFn_sub ((suppress q).act x) ((n:ℂ) • (attenuate q).act y),
    (suppress q).ae_act x,(attenuate q).ae_act y,
    Lp.coeFn_smul (n:ℂ) ((attenuate q).act y)] with t a b c d
  rw [a,Pi.sub_apply,b,d,Pi.smul_apply,c]
  change ∀ᵐ w ∂μ, ((weight q t • x t) - (n:ℂ) • ((weight q t * reading q t) • y t)) w = _
  rw [smul_smul]
  filter_upwards [Lp.coeFn_sub (weight q t • x t) (((n:ℂ) * (weight q t * reading q t)) • y t),
    Lp.coeFn_smul (weight q t) (x t),Lp.coeFn_smul ((n:ℂ) * (weight q t * reading q t)) (y t)]
      with w a b c
  rw [a,Pi.sub_apply,b,c,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem pointwise (q : ℂ[X]) (n : ℕ) (c : P) {t : ℝ} (ht : 0 ≤ t) :
    ‖weight q t * (moment (Real.sqrt t) (c * probeSum q n) -
        (n:ℂ)*reading q t * moment (Real.sqrt t) c)‖^2 ≤
      (n:ℝ)*(moment (Real.sqrt t) (HalfFock.adj c * c)).re := by
  have h := cost (Real.sqrt t) q n c
  rw [← Complex.ofReal_pow,Real.sq_sqrt ht,← noise_eq q ht] at h
  rw [norm_mul,mul_pow]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg ‖weight q t‖)).trans ?_
  have e := weight_noise q t
  have hp : 0 ≤ (moment (Real.sqrt t) (HalfFock.adj c * c)).re := by
    rw [HalfFock.Insertion.square_norm]
    exact sq_nonneg _
  calc
    _ = (‖weight q t‖^2 * noise q t) * ((n:ℝ)*(moment (Real.sqrt t) (HalfFock.adj c * c)).re) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) e

theorem estimate (q : ℂ[X]) (n : ℕ) (b : Test u) :
    ‖difference q n (packet u r (multiply u b (sample u q n))) (packet u r b)‖^2 ≤
      (n:ℝ) * budget u r b := by
  apply integrate_joint
  filter_upwards [difference_ae q n (packet u r (multiply u b (sample u q n))) (packet u r b),
    packet_gaussian u r (multiply u b (sample u q n)),packet_gaussian u r b,
    packet_gaussian u r (OrderTest.square b),HalfFock.Dilation.law_pos] with t h x y z ht
  filter_upwards [h,x,y,z] with w a b' c d
  rw [a,b',c,d]
  change ‖weight q t * (moment (Real.sqrt t) (surface u r w (OrderTest.times b (sample u q n))) -
    (n:ℂ)*reading q t * moment (Real.sqrt t) (surface u r w b))‖^2 ≤
    (n:ℝ) * (moment (Real.sqrt t) (surface u r w (OrderTest.times (OrderTest.adj b) b))).re
  rw [surface_mul,sample,scalar_right,surface_mul,surface_conj]
  exact pointwise q n _ ht.le
#print axioms sample_class
#print axioms difference_ae
#print axioms pointwise
#print axioms estimate
end ADM.Quantum.GravJoint.Local
