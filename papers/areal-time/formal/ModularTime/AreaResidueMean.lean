import ModularTime.AreaResidueCount

/-! Integrate the rounded spectral price over the uniform position in a
half-circle and prove that the formula realizes the cheapest possible lift. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.PhaseLattice
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Finset
variable {s r d u : ℝ} {n : ℕ}

theorem hit_indicator (s r d : ℝ) (k : ℕ) :
    hit s r d k = (Ioi (√(s*(r+k*d)))).indicator (fun _ => (1:ℝ)) := by
  funext u
  simp [hit,indicator]

theorem hit_int (s r d : ℝ) (k : ℕ) :
    IntervalIntegrable (hit s r d k) volume 0 1 := by
  rw [hit_indicator,intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (continuous_const.integrableOn_Ioc).indicator measurableSet_Ioi

theorem hit_mean (s r d : ℝ) (k : ℕ) :
    (∫ u in (0:ℝ)..1, hit s r d k u) = max (1-√(s*(r+k*d))) 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one,hit_indicator,
    setIntegral_indicator measurableSet_Ioi,Ioc_inter_Ioi,max_eq_right (sqrt_nonneg _),
    setIntegral_const,volume_real_Ioc,smul_eq_mul,mul_one]

theorem hits_int (s r d : ℝ) (n : ℕ) :
    IntervalIntegrable (fun u => ∑ k ∈ range n, hit s r d k u) volume 0 1 := by
  rw [show (fun u => ∑ k ∈ range n, hit s r d k u) = ∑ k ∈ range n, hit s r d k by
    funext u; rw [Finset.sum_apply]]
  exact IntervalIntegrable.sum (range n) (fun k _ => hit_int s r d k)

theorem lift_int (s r d : ℝ) (n : ℕ) : IntervalIntegrable (liftCost s r d n) volume 0 1 :=
  (intervalIntegrable_const (c := s+r)).add ((hits_int s r d n).const_mul d)

theorem price_eq (s r d : ℝ) (n : ℕ) :
    price s r d n = ∫ u in (0:ℝ)..1, liftCost s r d n u := by
  unfold price liftCost
  rw [intervalIntegral.integral_add intervalIntegrable_const ((hits_int s r d n).const_mul d),
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finset_sum (fun k _ => hit_int s r d k)]
  simp only [hit_mean]

theorem lift_min (h : Ready s r d n) (hu : u ∈ Icc (0:ℝ) 1) (k : ℕ) :
    liftCost s r d n u ≤ s+r+d*k ↔ s+u^2/s ≤ s+r+d*k := by
  rw [lattice_count h hu,add_le_add_iff_left,mul_le_mul_iff_right₀ h.step,
    Nat.cast_le,Nat.ceil_le,div_le_iff₀ h.step]
  constructor <;> intro ht <;> linarith only [ht]

theorem lift_upper (h : Ready s 0 d n) (hu : u ∈ Icc (0:ℝ) 1) :
    liftCost s 0 d n u ≤ s+u^2/s+d := by
  rw [lattice_count h hu,sub_zero,add_zero]
  have hp := h.pos
  have hd := h.step
  have hs := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one
    (show 0 ≤ u^2/s/d by positivity)) hd
  rw [mul_add,mul_div_cancel₀ _ hd.ne'] at hs
  linarith only [hs]

end ModularTime.Gowdy.HistoryReader.PhaseLattice
