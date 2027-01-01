import ModularTime.AreaClockFlag

/-! A clock derivative measured with weight (1+k)^a and an
excitation observable k. The critical power of the detectable
occupation is b=(1+a)/2. -/
noncomputable section
namespace ModularTime.Gowdy.ClockTrace
open Real Set Finset
set_option maxHeartbeats 1200000
variable {a k E D S : ℝ}

def expo (a : ℝ) := (1+a)/2
def tariff (a E D k : ℝ) := weight (k/E) ((1+k)^a/D^2)
def bill (a E D S : ℝ) := max (E/S) (D*√E/S^expo a)

theorem expo_mem (ha : a ∈ Icc (0:ℝ) 1) : expo a ∈ Icc (1/2:ℝ) 1 := by
  unfold expo
  constructor <;> linarith only [ha.1,ha.2]

theorem half_power (ha : a ∈ Icc (0:ℝ) 1) (hk : 0 ≤ k) :
    k^expo a ≤ √(k*(1+k)^a) ∧ √(k*(1+k)^a) ≤ (1+k)^expo a := by
  have he (z : ℝ) (hz : 0 ≤ z) : z^expo a = √(z*z^a) := by
    rcases hz.eq_or_lt with rfl|hp
    · rw [Real.zero_rpow (by linarith only [(expo_mem ha).1] : expo a ≠ 0),
        zero_mul,Real.sqrt_zero]
    rw [show z*z^a = z^(1+a) by rw [Real.rpow_add hp,Real.rpow_one],
      Real.sqrt_eq_rpow,← Real.rpow_mul hz,expo,div_eq_mul_one_div]
  rw [he k hk,he (1+k) (by positivity)]
  exact ⟨Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hk (le_add_of_nonneg_left zero_le_one) ha.1) hk),
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (by positivity))⟩

theorem tariff_eq (hE : 0 < E) (hD : 0 < D) (hk : 0 ≤ k) (a : ℝ) :
    tariff a E D k = min (k/E) (√(k*(1+k)^a)/(D*√E)) := by
  unfold tariff weight
  rw [div_mul_div_comm,Real.sqrt_div (by positivity),Real.sqrt_mul hE.le,
    Real.sqrt_sq hD.le,mul_comm (√E) D]

theorem tariff_nn (hE : 0 < E) (hk : 0 ≤ k) (a D : ℝ) :
    0 ≤ tariff a E D k := nonneg (div_nonneg hk hE.le) _

theorem interpolate (ha : a ∈ Icc (0:ℝ) 1) (hk : 0 ≤ k) (hS : 0 < S) :
    min 1 (k/S) ≤ k^expo a / S^expo a := by
  rw [← Real.div_rpow hk hS.le]
  rcases le_total (k/S) 1 with h|h
  · rw [min_eq_right h]
    by_cases hz : k = 0
    · rw [hz,zero_div]
      exact Real.rpow_nonneg le_rfl _
    have h0 := div_pos (lt_of_le_of_ne hk (Ne.symm hz)) hS
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge h0 h (expo_mem ha).2
  rw [min_eq_left h]
  exact Real.one_le_rpow h (by linarith only [(expo_mem ha).1])

theorem clipped_cost (ha : a ∈ Icc (0:ℝ) 1) (hk : 0 ≤ k)
    (hE : 0 < E) (hD : 0 < D) (hS : 0 < S) :
    min 1 (k/S) ≤ bill a E D S * tariff a E D k := by
  rw [tariff_eq hE hD hk]
  rcases le_total (k/E) (√(k*(1+k)^a)/(D*√E)) with he|he
  · rw [min_eq_left he]
    apply (min_le_right _ _).trans
    exact le_trans (le_of_eq (show k/S = E/S*(k/E) by field_simp))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [min_eq_right he]
  calc
    _ ≤ k^expo a / S^expo a := interpolate ha hk hS
    _ ≤ √(k*(1+k)^a)/S^expo a :=
      div_le_div_of_nonneg_right (half_power ha hk).1 (by positivity)
    _ = (D*√E/S^expo a)*(√(k*(1+k)^a)/(D*√E)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem trace_clip {I : Type*} [Fintype I] (v k : I → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hk : ∀ i, 0 ≤ k i) (ha : a ∈ Icc (0:ℝ) 1)
    (hE : 0 < E) (hD : 0 < D) (hS : 0 < S)
    (h : ∑ i, v i*tariff a E D (k i) ≤ 3) :
    ∑ i, v i*min 1 (k i/S) ≤ 3*bill a E D S := by
  have hb : 0 ≤ bill a E D S := (div_nonneg hE.le hS.le).trans (le_max_left _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right h hb)
  rw [sum_mul]
  exact sum_le_sum (fun i _ => (mul_le_mul_of_nonneg_left
    (clipped_cost ha (hk i) hE hD hS) (hv i)).trans_eq (by ring))

end ModularTime.Gowdy.ClockTrace
