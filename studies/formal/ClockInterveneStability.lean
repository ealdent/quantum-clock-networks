import Formal.ClockInterveneSpread

/-! A bound for a stationary alternative with the wrong Hamiltonian.
No factor in the estimate depends on the size or energies of a finite
hidden memory. It covers a residual interaction across the cut at readout. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Finset Complex
open scoped ComplexConjugate

variable {L Y : Type} [Fintype L] [Fintype Y]

def pass (f : L → Vector) (i j : Bool) := ∑ k, (born (dm (f k)) (accept i j)).re

theorem ensemble_tilt (f : L → Vector) (n : ∑ k, StillGround.mass (f k) = 1)
    (a : L → ℝ) (i j : Bool) (t : ℝ) (ht : 0 ≤ t) :
    2 * 28764 * t * |pass f i j - 1/2| ≤
      177870 * ((∑ k, StillGround.mass (miss (f k) (a k))) + t^2) := by
  have tilt_sum : pass f i j - 1/2 = ∑ k, tilt (f k) i j := by
    rw [pass]
    simp only [tilt,div_eq_mul_inv,sum_sub_distrib,← sum_mul,n]
  rw [tilt_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
    (by positivity : 0 ≤ 2 * 28764 * t)) ?_
  rw [mul_sum]
  have h := sum_le_sum (s := univ) fun k _ => tilt_bound (f k) (a k) t ht i j
  simpa only [← mul_sum,sum_add_distrib,n,mul_one] using h

/-- No division by a postselection probability. Each slice can be
assigned its own real energy. Minimize the bound over the free scale. -/
theorem required_error (f : L → Vector) (n : ∑ k, StillGround.mass (f k) = 1)
    (a : L → ℝ) (i j : Bool) :
    (4794/29645 * |pass f i j - 1/2|)^2 ≤ ∑ k, StillGround.mass (miss (f k) (a k)) := by
  have h := ensemble_tilt f n a i j (4794/29645 * |pass f i j - 1/2|) (by positivity)
  linarith

def weight (f : Y → Vector) := ∑ y, StillGround.mass (f y)

def energyError (T : (Y → Vector) → Y → Vector) (δ : ℝ) :=
  ∀ f, weight (T f) ≤ δ^2 * weight f

/-- A stationary ensemble is specified by its possibly subnormalized
energy eigenvectors. E is the hidden energy in its own basis. T may
include a joint interaction or a device calibration error. -/
def actualLaw (E : Y → ℝ) (T : (Y → Vector) → Y → Vector) (a : L → ℝ)
    (f : L → Y → Vector) :=
  ∀ k y, device (f k y) + (E y : ℂ) • f k y + T (f k) y = (a k : ℂ) • f k y

omit [Fintype L] [Fintype Y] in
theorem slice_error (E : Y → ℝ) (T : (Y → Vector) → Y → Vector) (a : L → ℝ)
    (f : L → Y → Vector) (law : actualLaw E T a f) (k : L) (y : Y) :
    miss (f k y) (a k - E y) = -T (f k) y := by
  funext x
  have m := congrFun (law k y) x
  simp only [miss, Pi.sub_apply,Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul,ofReal_sub] at m ⊢
  linear_combination m

theorem imperfect_law (E : Y → ℝ) (T : (Y → Vector) → Y → Vector) (a : L → ℝ)
    (f : L → Y → Vector) (n : ∑ k, weight (f k) = 1) (law : actualLaw E T a f)
    (δ : ℝ) (d : 0 ≤ δ) (small : energyError T δ) (i j : Bool) :
    4794/29645 * |(∑ k, pass (f k) i j) - 1/2| ≤ δ := by
  let u : L × Y → Vector := fun p => f p.1 p.2
  have normed : ∑ p, StillGround.mass (u p) = 1 := by rw [Fintype.sum_prod_type]; exact n
  have h := required_error u normed (fun p => a p.1 - E p.2) i j
  rw [show pass u i j = ∑ k, pass (f k) i j by rw [pass,Fintype.sum_prod_type]; rfl,
    Fintype.sum_prod_type] at h
  have b : (∑ k, ∑ y, StillGround.mass (miss (f k y) (a k - E y))) ≤ δ^2 := by
    simp_rw [slice_error E T a f law]
    have t := sum_le_sum (s := univ) fun k _ => small (f k)
    rw [← mul_sum,n,mul_one] at t
    simpa [weight,StillGround.mass] using t
  have v := h.trans b
  exact le_of_sq_le_sq v d

theorem perfect_needs_error (E : Y → ℝ) (T : (Y → Vector) → Y → Vector) (a : L → ℝ)
    (f : L → Y → Vector) (n : ∑ k, weight (f k) = 1) (law : actualLaw E T a f)
    (δ : ℝ) (d : 0 ≤ δ) (small : energyError T δ) (i j : Bool)
    (perfect : (∑ k, pass (f k) i j) = 1) : 2397/29645 ≤ δ := by
  have h := imperfect_law E T a f n law δ d small i j
  rw [perfect,abs_of_pos (by norm_num : (0:ℝ) < 1 - 1/2)] at h
  linarith

end ClockNetwork.Intervene.Relay
