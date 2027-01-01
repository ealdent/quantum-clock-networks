import ModularTime.AreaSineSum

/-! From single-mode comparisons to the cost of a whole clock law.
The hypotheses give the high-mode shape of the reference in one
transported frame. No regularity of the clock probabilities is used. -/
noncomputable section
namespace ModularTime.Gowdy.History
open Real Finset Cov
set_option maxHeartbeats 1200000

variable {J N : ℕ} {D δ c C b p M : ℝ}
variable {I : Type*} [Fintype I]

def pairMean (w : I → ℝ) (f : I → I → ℝ) := ∑ s, w s * ∑ t, w t*f s t

theorem mean_mono {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {f g : I → I → ℝ}
    (h : ∀ s t, f s t ≤ g s t) : pairMean w f ≤ pairMean w g :=
  sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left
    (sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (h s t) (hw t))) (hw s))

theorem mean_mul (w : I → ℝ) (f : I → I → ℝ) (a : ℝ) :
    pairMean w (fun s t => a*f s t) = a*pairMean w f := by
  unfold pairMean
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  rw [mul_left_comm a]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem mean_band (w : I → ℝ) (p : ℝ) (A : ℕ → I → Cov) (J N : ℕ) :
    pairMean w (fun s t => band p J N (fun j => (A j s).loss (A j t))) =
      band p J N (fun j => spread w (A j)) := by
  unfold pairMean band spread
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl (fun _ _ => by ring)

theorem band_mono {f g : ℕ → ℝ} (h : ∀ j ∈ Icc J N, f j ≤ g j) :
    band b J N f ≤ band b J N g :=
  sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (by positivity))

/-- Wave comparison with the real powers absorbed in the local bound. -/
theorem pair_band (hJ : 0 < J) (hd : 0 ≤ δ) (hu : δ^2 ≤ D)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (f : ℕ → ℝ)
    (hl : ∀ j ∈ Icc J N, c*(j:ℝ)^b*wave δ j ≤ (j:ℝ)^p*f j)
    (hr : ∀ j ∈ Icc J N, (j:ℝ)^p*f j ≤ C*(j:ℝ)^b*wave δ j) :
    c*band b J N (kernel δ) ≤ charge b J*band p J N f ∧
    band p J N f ≤ (C*(2+D))*band b J N (kernel δ) := by
  have ht : 0 ≤ charge b J := by unfold charge; positivity
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left (full_band b hJ hd N) hc)
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ ht
    unfold band
    rw [mul_sum]
    exact sum_le_sum (fun i hi => by rw [← mul_assoc]; exact hl i hi)
  · unfold band
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have h1 : 1 ≤ (i:ℝ) := by exact_mod_cast (hJ.trans_le (mem_Icc.mp hi).1)
    exact (hr i hi).trans ((mul_le_mul_of_nonneg_left (upper_wave h1 hu)
      (by positivity : 0 ≤ C*(i:ℝ)^b)).trans_eq (by ring))

theorem floor_band {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (A : ℕ → I → Cov) (hA : ∀ j, ∀ i, (A j i).ground)
    (hm : ∀ j ∈ Icc J N, mass w (A j) ≤ M) (p : ℝ) :
    2*band p J N (fun j => base w (A j)) ≤ band p J N (fun j => spread w (A j)) ∧
    band p J N (fun j => spread w (A j)) ≤ (M+1)*band p J N (fun j => base w (A j)) := by
  have hh (j : ℕ) : spread w (A j) = (mass w (A j)+1)*base w (A j) := by
    have h := mass_ge hw hs (hA j)
    rw [base_eq hw hs (hA j),mul_div_cancel₀ _ (by linarith)]
  have hu (i : ℕ) : 0 ≤ base w (A i) := by unfold base; linarith only [mass_ge hw hs (hA i)]
  unfold band
  rw [mul_sum,mul_sum]
  constructor
  · apply sum_le_sum
    intro i _
    dsimp only
    rw [hh,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith only [mass_ge hw hs (hA i)]) (hu i)) (by positivity)
  · apply sum_le_sum
    intro i hi
    dsimp only
    rw [hh,mul_left_comm (M+1)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith only [hm i hi]) (hu i)) (by positivity)

end ModularTime.Gowdy.History
