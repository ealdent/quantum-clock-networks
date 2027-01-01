import ModularTime.AreaClockScale

/-! Static transfer to an error bound and back. The high spectral
part can be discarded without assuming that the risk effect commutes
with the field energy. -/
noncomputable section
namespace ModularTime.Gowdy.ClockTrace
open Real Finset Set
set_option maxHeartbeats 1250000

variable {I : Type*} [Fintype I] {k v : I → ℝ} {a E D S C F L H : ℝ}

theorem cutoff (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (hS : 0 < S) (hC : 0 ≤ C)
    (hl : L ≤ C * ∑ i, if k i ≤ S then v i*((1+k i)/S) else 0)
    (hh : H ≤ C * ∑ i, if k i ≤ S then 0 else v i)
    (hf : F ≤ 2*(L+H)) :
    F ≤ 2*C*(1/S + ∑ i, v i*min 1 (k i/S)) := by
  have h1 (i : I) :
      (if k i ≤ S then v i*((1+k i)/S) else 0) +
        (if k i ≤ S then 0 else v i) ≤ v i/S + v i*min 1 (k i/S) := by
    split_ifs with h
    · rw [min_eq_right ((div_le_one hS).mpr h)]
      exact le_of_eq (by ring)
    · rw [min_eq_left ((one_le_div hS).mpr (le_of_not_ge h)),zero_add,mul_one]
      exact le_add_of_nonneg_left (div_nonneg (hv i) hS.le)
  have ht := sum_le_sum (s:=univ) (fun i _ => h1 i)
  rw [sum_add_distrib,sum_add_distrib,← sum_div,hs] at ht
  linarith only [mul_le_mul_of_nonneg_left ht hC,hl,hh,hf]

theorem upper (hk : ∀ i, 0 ≤ k i) (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (hS : 0 < S) (hC : 0 ≤ C) (ha : a ∈ Icc (0:ℝ) 1)
    (hE : 0 < E) (hD : 0 < D) (h : ∑ i, v i*tariff a E D (k i) ≤ 3)
    (hl : L ≤ C * ∑ i, if k i ≤ S then v i*((1+k i)/S) else 0)
    (hh : H ≤ C * ∑ i, if k i ≤ S then 0 else v i)
    (hf : F ≤ 2*(L+H)) :
    F ≤ 2*C*(1/S + 3*bill a E D S) :=
  (cutoff hv hs hS hC hl hh hf).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (trace_clip v k hv hk ha hE hD hS h)) (by positivity))

theorem power_majorant (ha : a ∈ Icc (0:ℝ) 1) {k : ℝ} (hk : 0 ≤ k) (hS : 0 < S) :
    (1+k)^expo a ≤ S^expo a * (1+(1+k)/S) := by
  rw [← div_le_iff₀' (by positivity : 0 < S^expo a),← Real.div_rpow (by positivity) hS.le]
  have h0 : 0 < (1+k)/S := by positivity
  rcases le_total 1 ((1+k)/S) with h|h
  · apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h (expo_mem ha).2
  exact (Real.rpow_le_one h0.le h (by linarith only [(expo_mem ha).1])).trans
    (le_add_of_nonneg_right h0.le)

theorem alt (hk : ∀ i, 0 ≤ k i) (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (hS : 1 ≤ S) (ha : a ∈ Icc (0:ℝ) 1) (hE : 0 < E) (hD : 0 < D)
    (hm : ∑ i, v i*k i ≤ S) :
    ∑ i, v i*tariff a E D (k i) ≤ 3*S^expo a/(D*√E) := by
  have hp : 0 < S := one_pos.trans_le hS
  have ht (i : I) : v i*tariff a E D (k i) ≤
      (S^expo a/(D*√E)) * (v i + (v i + v i*k i)/S) := by
    rw [tariff_eq hE hD (hk i)]
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (hv i))
    have h1 := (half_power ha (hk i)).2.trans (power_majorant ha (hk i) hp)
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ D*√E)) (hv i))
    exact le_of_eq (by ring)
  apply le_trans (sum_le_sum (s:=univ) (fun i _ => ht i))
  rw [← mul_sum,sum_add_distrib,← sum_div,sum_add_distrib,hs]
  have he : 1+(1+∑ i, v i*k i)/S ≤ 3 := by
    have := (div_le_iff₀ hp).mpr (show 1+∑ i, v i*k i ≤ 2*S by linarith)
    linarith
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ S^expo a/(D*√E))).trans_eq (by ring)

theorem dilute {q A : ℝ} (hS : 0 < S) (hE : 0 < E) (hD : 0 < D)
    (hA : A ≤ 3*S^expo a/(D*√E)) (hq : 0 ≤ q) (hu : q ≤ D*√E/(3*S^expo a)) :
    q*A ≤ 1 := by
  apply le_trans (mul_le_mul_of_nonneg_left hA hq)
  have he : 0 < 3*S^expo a := by positivity
  rw [← mul_div_assoc,div_le_one (by positivity)]
  exact (le_div_iff₀ he).mp hu

end ModularTime.Gowdy.ClockTrace
