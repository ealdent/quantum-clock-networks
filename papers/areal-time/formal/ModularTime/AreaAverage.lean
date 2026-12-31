import ModularTime.AreaSpacing
import ModularTime.GowMean

/-! Logarithmic averaging with adversarial calibration bias and a cubic
budget for the state-induced errors. No pointwise decay is required. -/
noncomputable section
namespace ModularTime.Gowdy.Pair
open Real Filter Set Finset
open scoped Topology
set_option maxHeartbeats 900000

variable {ι : Type*} {S : Finset ι} {h p q : ι → ℝ} {x c D K E : ℝ}

def estimate (S : Finset ι) (h p : ι → ℝ) (c : ℝ) :=
  (∑ i ∈ S, h i*read c (h i) (p i))/(∑ i ∈ S, h i)

theorem deviations (hh : ∀ i, 0 < h i)
    (he : (∑ i ∈ S, (p i-q i)^2/(h i)^3) ≤ E) :
    |∑ i ∈ S, (p i-q i)/h i| ≤ √((∑ i ∈ S, h i)*E) := by
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun i => √(h i))
    (fun i => (p i-q i)/(h i*√(h i)))
  have a (i : ι) : √(h i)*((p i-q i)/(h i*√(h i))) = (p i-q i)/h i := by
    have hi := hh i
    field_simp
  have b (i : ι) : ((p i-q i)/(h i*√(h i)))^2 = (p i-q i)^2/(h i)^3 := by
    rw [div_pow,mul_pow,Real.sq_sqrt (hh i).le];ring
  simp_rw [a,b,Real.sq_sqrt (hh _).le] at hcs
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact hcs.trans (mul_le_mul_of_nonneg_left he (sum_nonneg fun i _ => (hh i).le))

theorem error_bound (hh : ∀ i, 0 < h i) (hW : 0 < ∑ i ∈ S, h i)
    (hc : 0 ≤ c) (hE : 0 ≤ E)
    (hm : ∀ i ∈ S, |read c (h i) (q i) - x| ≤ D+K*(h i)^2)
    (he : (∑ i ∈ S, (p i-q i)^2/(h i)^3) ≤ E) :
    |estimate S h p c - x| ≤ D + K*(∑ i ∈ S, (h i)^3)/(∑ i ∈ S, h i) +
      c*√(E/(∑ i ∈ S, h i)) := by
  let W := ∑ i ∈ S, h i
  have eq : (∑ i ∈ S, h i*read c (h i) (p i)) - W*x =
      (∑ i ∈ S, h i*(read c (h i) (q i)-x))+c*∑ i ∈ S, (p i-q i)/h i := by
    unfold W
    rw [sum_mul,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    apply sum_congr rfl;intro i _
    have hi := hh i
    unfold read
    field_simp;ring
  have ht : |∑ i ∈ S, h i*(read c (h i) (q i)-x)| ≤
      D*W + K*(∑ i ∈ S, (h i)^3) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold W
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum;intro i hi
    rw [abs_mul,abs_of_pos (hh i)]
    exact (mul_le_mul_of_nonneg_left (hm i hi) (hh i).le).trans_eq (by ring)
  have hs : √(W*E) = √(E/W)*W := by
    have hp : 0 < W := hW
    rw [show W*E = (E/W)*W^2 by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hp.le]
  unfold estimate
  rw [div_sub' hW.ne',eq,abs_div,abs_of_pos hW,div_le_iff₀ hW]
  refine (abs_add_le _ _).trans ((add_le_add (d:=c*√(W*E)) ht ?_).trans_eq ?_)
  · exact (abs_mul c _).le.trans (mul_le_mul
      (abs_of_nonneg hc).le (deviations hh he) (abs_nonneg _) hc)
  · change D*W+K*(∑ i ∈ S, (h i)^3)+c*√(W*E) =
      (D+K*(∑ i ∈ S, (h i)^3)/W+c*√(E/W))*W
    have hp : 0 < W := hW
    rw [hs]
    field_simp

def odd (i : ℕ) := (2*(i:ℝ)+1)⁻¹
def oddWeight (n : ℕ) := ∑ i ∈ range n, odd i

theorem odd_pos (i : ℕ) : 0 < odd i := by unfold odd;positivity
theorem odd_le (i : ℕ) : odd i ≤ tick i := by
  unfold odd tick
  apply inv_anti₀ (by positivity)
  linarith [Nat.cast_nonneg (α:=ℝ) i]

theorem odd_diverges : Tendsto oddWeight atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => (odd_pos i).le)).mp
  intro h
  apply no_tick
  apply Summable.of_norm_bounded (h.mul_left 2)
  intro i
  rw [Real.norm_eq_abs,abs_of_pos (tick_pos i)]
  unfold tick odd;field_simp;linarith

theorem odd_cubic : Summable (fun i => odd i ^ 3) := by
  apply Summable.of_norm_bounded (tick_sum (j:=3) (by decide))
  intro i
  rw [Real.norm_eq_abs,abs_of_pos (pow_pos (odd_pos i) 3)]
  exact pow_le_pow_left₀ (odd_pos i).le (odd_le i) _

end ModularTime.Gowdy.Pair
