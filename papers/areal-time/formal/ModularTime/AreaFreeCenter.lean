import ModularTime.AreaRisk

/-! Weighted speed of the error moments on a unit sphere. Removing
the radial direction gives a term which survives at small occupation
exponents. No joint diagonalization with the field energy is used. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Finset
set_option maxHeartbeats 1450000

variable {ι : Type*} [Fintype ι] {f v w g : ι → ℝ}

def moment (g f : ι → ℝ) := ∑ i, g i*f i^2
def change (g f v : ι → ℝ) := ∑ i, g i*f i*v i
def inverse (w f : ι → ℝ) := ∑ i, f i^2/w i
def tilted (w g f : ι → ℝ) := ∑ i, g i*f i^2/w i
def weightedSq (w g f : ι → ℝ) := ∑ i, g i^2*f i^2/w i

theorem centered_cost (w g f : ι → ℝ) (c : ℝ) :
    ∑ i, ((g i-c)*f i)^2/w i =
      weightedSq w g f-2*c*tilted w g f+c^2*inverse w f := by
  unfold weightedSq tilted inverse
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by ring)

theorem centered (hw : ∀ i, 0 < w i) (ht : ∑ i, f i*v i = 0) (g : ι → ℝ) (c : ℝ) :
    change g f v ^ 2 ≤
      (weightedSq w g f-2*c*tilted w g f+c^2*inverse w f)*moment w v := by
  rw [← centered_cost]
  have he : change g f v = ∑ i, (g i-c)*f i*v i := by
    simp_rw [sub_mul,sum_sub_distrib,mul_assoc c,← mul_sum,ht,mul_zero,sub_zero,change]
  rw [he]
  exact Design.weighted_Cauchy _ _ hw

theorem tangent (hw : ∀ i, 0 < w i) (ht : ∑ i, f i*v i = 0) (g : ι → ℝ)
    (hp : 0 < inverse w f) :
    change g f v ^ 2 ≤ (weightedSq w g f-(tilted w g f)^2/inverse w f)*moment w v := by
  have he : weightedSq w g f-(tilted w g f)^2/inverse w f =
      weightedSq w g f-2*(tilted w g f/inverse w f)*tilted w g f+
        (tilted w g f/inverse w f)^2*inverse w f := by
    field_simp
    ring
  rw [he]
  exact centered hw ht _ _

theorem plain_speed (ht : ∑ i, f i*v i = 0) (hn : ∑ i, f i^2 = 1) (g : ι → ℝ)
    (hg : ∀ i, g i ≤ 1) (hp : ∀ i, 0 ≤ g i) :
    change g f v^2 ≤ moment (fun i => g i^2) f*(1-moment g f)*(∑ i, v i^2) := by
  have hi : 0 < inverse (fun _ : ι => 1) f := by simp only [inverse,div_one,hn,zero_lt_one]
  have h := tangent (fun i : ι => one_pos) ht g hi
  have h0 : 0 ≤ moment g f := sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
  have h1 : moment (fun i => g i^2) f ≤ moment g f :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (by dsimp only; rw [sq]; exact mul_le_of_le_one_right (hp i) (hg i)) (sq_nonneg _)
  simp only [inverse,weightedSq,tilted,moment,div_one,one_mul,hn] at h
  unfold moment at *
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right h1 h0]

end ModularTime.Gowdy.Window
