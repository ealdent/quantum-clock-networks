import TorusOrbitEnergy

/-! # Uniform weighted phase-space estimate for the Einstein clock -/

noncomputable section
namespace ADM.Quantum.Osgood.Noise

open LatticeCharge (Site idx)
open LatticeAtlas (coefficient site)
open TensorForm (K)
open TorusAtlas (Atlas Coord weakCoord weaken)
open TorusAtlas.Clip (domain domain_iff)

set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

variable {s c a B : ℝ} {u : Atlas s c} {d : ChartState}

/-- Both real readings at a site have the same spatial frequency. -/
private theorem stiffness_total (x : Coord) (R : Finset Site) :
    bandTotal R (fun b => lapWeight b * bandSquare x b) ≤
      2 * stiffness (weakCoord x) := by
  let eval := (ContinuousLinearMap.apply ℝ ℝ (weakCoord x)).comp
    (ContinuousLinearMap.apply ℝ (Coord →L[ℝ] ℝ) (weakCoord x))
  have hs : Summable (fun j => gradientMode j (weakCoord x) * gradientMode j (weakCoord x)) :=
    (mass_sum gradientMode_norm).mapL eval
  simp only [gradientMode_eval, ← sq] at hs
  have h (k : Fin 2) :
      ∑ i ∈ R, siteFreq i ^ 2 * coefficient x.2 (idx i k) ^ 2 ≤ stiffness (weakCoord x) := by
    have hi : Function.Injective (fun i => idx i k) := fun _ _ e => congrArg site e
    simp only [siteFreq_eq _ k, ← mul_pow, stiffness_value]
    rw [← Finset.sum_image (f := fun j => (K j * coefficient x.2 j) ^ 2) hi.injOn]
    exact hs.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  simp [bandTotal, lapWeight, bandSquare, bandRead, mul_add, Finset.sum_add_distrib, two_mul]
  exact add_le_add (h 0) (h 1)

private def phaseEnergy (d : ChartState) (b : Band) :=
  (1 + lapWeight b) * bandSquare d.2.1 b + inertia d.1 * bandSquare d.2.2 b

private theorem phaseEnergy_total (d : ChartState) (R : Finset Site) :
    bandTotal R (phaseEnergy d) ≤ 2 * vacuumEnergy (weaken d) := by
  have h := add_le_add (add_le_add (bandSq_sum d.2.1 R) (stiffness_total d.2.1 R))
    (mul_le_mul_of_nonneg_left (bandSq_sum d.2.2 R) (inertia_pos d.1).le)
  rw [vacuumEnergy_eval]
  simp only [bandTotal, phaseEnergy, add_mul, one_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum] at h ⊢
  linarith only [h]

private theorem pair_bound (t : ℝ) (x : Coord) (b : Band) :
    (|t * bandRead x b 0| + |t * bandRead x b 1|) ^ 2 ≤
      2 * t ^ 2 * bandSquare x b := by
  refine add_sq_le.trans_eq ?_
  rw [sq_abs, sq_abs, mul_pow, mul_pow, bandSquare]
  ring

private theorem mag_sub (L M : Differential) (b : Band) :
    magBand (L - M) b ^ 2 ≤ 2 * (magBand L b ^ 2 + magBand M b ^ 2) := by
  refine (pow_le_pow_left₀ (magBand_nonneg _ _) ?_ 2).trans add_sq_le
  simp only [magBand, posBand, momBand, ContinuousLinearMap.sub_apply]
  refine (add_le_add (add_le_add (abs_sub _ _) (abs_sub _ _))
    (add_le_add (abs_sub _ _) (abs_sub _ _))).trans_eq ?_
  ring

/-- The inverse frequency weight pays for one of the two spatial derivatives. -/
private theorem vacuum_bound (hd : d ∈ domain s a) (b : Band) :
    (1 / bandFreq b ^ 2) * magBand (vacuumJet d) b ^ 2 ≤
      16 * (2 + timeBudget s a) * phaseEnergy d b := by
  have hx : posBand (vacuumJet d) b ^ 2 ≤
      2 * (2 * (1 + lapWeight b)) ^ 2 * bandSquare d.2.1 b := by
    simp only [posBand, vacuum_position]
    exact pair_bound _ _ _
  have hp : momBand (vacuumJet d) b ^ 2 ≤
      2 * (2 * inertia d.1) ^ 2 * bandSquare d.2.2 b := by
    simp only [momBand, vacuum_momentum]
    exact pair_bound _ _ _
  have ht := timeBudget_pos s a
  have hl : 1 + lapWeight b ≤ (2 + timeBudget s a) * bandFreq b ^ 2 :=
    (lap_bound b).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht.le) (sq_nonneg _))
  have hi : inertia d.1 ≤ (2 + timeBudget s a) * bandFreq b ^ 2 :=
    ((inertia_bounds hd).1.trans (le_add_of_nonneg_left (by norm_num))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (bandFreq_one b)))
  rw [one_div, inv_mul_le_iff₀ (pow_pos (bandFreq_pos b) _), magBand]
  refine add_sq_le.trans ((mul_le_mul_of_nonneg_left (add_le_add hx hp)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  unfold phaseEnergy
  linarith only [mul_le_mul_of_nonneg_right hl
    (mul_nonneg (add_nonneg zero_le_one (lap_nonneg b)) (bandSquare_pos d.2.1 b)),
    mul_le_mul_of_nonneg_right hi (mul_nonneg (inertia_pos d.1).le (bandSquare_pos d.2.2 b))]

/-- The correction to the oscillator has no momentum component. -/
private theorem mass_bound (c : ℝ) (hd : d ∈ domain s a) (b : Band) :
    bandFreq b ^ 2 * magBand ((-Real.exp d.1 / c) • massJet d) b ^ 2 ≤
      8 * (Real.exp (s + a) / c) ^ 2 * phaseEnergy d b := by
  have hm : magBand ((-Real.exp d.1 / c) • massJet d) b ^ 2 ≤
      2 * ((-Real.exp d.1 / c) * 2) ^ 2 * bandSquare d.2.1 b := by
    simp only [magBand, posBand, momBand, ContinuousLinearMap.smul_apply, smul_eq_mul,
      massJet_position, massJet_momentum, mul_zero, abs_zero, add_zero, ← mul_assoc]
    exact pair_bound _ _ _
  have h : (-Real.exp d.1 / c) ^ 2 ≤ (Real.exp (s + a) / c) ^ 2 := by
    rw [div_pow, neg_sq, div_pow]
    have ht := (abs_le.mp (domain_iff.mp hd).1).2
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (by linarith)) _) (sq_nonneg _)
  have hk : bandFreq b ^ 2 ≤ 1 + lapWeight b := by
    cases b with
    | inl _ => norm_num [bandFreq, lapWeight]
    | inr _ => exact le_add_of_nonneg_left zero_le_one
  have hx : bandFreq b ^ 2 * bandSquare d.2.1 b ≤ phaseEnergy d b :=
    (mul_le_mul_of_nonneg_right hk (bandSquare_pos _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg (inertia_pos _).le (bandSquare_pos _ _)))
  refine (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8))
    hx (mul_nonneg (sq_nonneg _) (bandSquare_pos _ _)) (by positivity))
  exact le_of_eq (by ring)

private theorem remainder_bound (h : RateRemainder u a B) (hd : d ∈ domain s a) (b : Band) :
    bandFreq b ^ 2 * magBand (vacuumRemainder u d) b ^ 2 ≤
      B ^ 2 * (sizeTT d ^ 2 * (1 / bandFreq b ^ 4)) := by
  have hb := bandFreq_pos b
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (magBand_nonneg _ _) (h d hd b) 2) (sq_nonneg _)).trans ?_
  calc
    _ = B ^ 2 * (sizeTT d ^ 2 * (1 / bandFreq b ^ 4)) / bandFreq b ^ 6 := by field_simp
    _ ≤ _ := div_le_self (by positivity) (one_le_pow₀ (bandFreq_one b))

private def energyFactor (s c a : ℝ) :=
  16 * ((Real.exp (s + a) / c) ^ 2 + (2 + timeBudget s a))

private theorem energyFactor_nonneg (s c a : ℝ) : 0 ≤ energyFactor s c a := by
  have ht := timeBudget_pos s a
  unfold energyFactor
  positivity

private theorem einstein_band (h : RateRemainder u a B) (hd : d ∈ domain s a) (b : Band) :
    bandFreq b ^ 2 * magBand (clockJet u d - (-Real.exp d.1 / c) • vacuumJet d) b ^ 2 +
      (1 / bandFreq b ^ 2) * magBand (vacuumJet d) b ^ 2 ≤
    (energyFactor s c a + 2 * B ^ 2) *
      (phaseEnergy d b + sizeTT d ^ 2 * (1 / bandFreq b ^ 4)) := by
  have split : clockJet u d - (-Real.exp d.1 / c) • vacuumJet d =
      vacuumRemainder u d - (-Real.exp d.1 / c) • massJet d := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [vacuumRemainder, oscillatorJet, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [split]
  have h₁ := mul_le_mul_of_nonneg_left
    (mag_sub (vacuumRemainder u d) ((-Real.exp d.1 / c) • massJet d) b) (sq_nonneg (bandFreq b))
  have h₂ := mul_nonneg (energyFactor_nonneg s c a)
    (show 0 ≤ sizeTT d ^ 2 * (1 / bandFreq b ^ 4) by positivity)
  have h₃ := mul_nonneg (sq_nonneg B) (show 0 ≤ phaseEnergy d b from
    add_nonneg (mul_nonneg (add_nonneg zero_le_one (lap_nonneg b)) (bandSquare_pos _ _))
      (mul_nonneg (inertia_pos _).le (bandSquare_pos _ _)))
  unfold energyFactor at h₂ ⊢
  linarith only [h₁, h₂, h₃, remainder_bound h hd b, mass_bound c hd b, vacuum_bound hd b]

/-- The physical weighted squares are controlled on every finite section by
one constant for the whole window, before differentiating the clipping map. -/
theorem einstein_sum {s c a : ℝ} {u : TorusAtlas.Atlas s c} (w : TorusAtlas.Clip.Window u a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d ∈ TorusAtlas.Clip.domain s a, ∀ R : Finset LatticeCharge.Site,
      bandTotal R (fun b =>
        bandFreq b ^ 2 * magBand (clockJet u d - (-Real.exp d.1 / c) • vacuumJet d) b ^ 2 +
        (1 / bandFreq b ^ 2) * magBand (vacuumJet d) b ^ 2) ≤
      C * vacuumEnergy (TorusAtlas.weaken d) := by
  obtain ⟨B, _, h⟩ := actual_remainder w
  have ht := timeBudget_pos s a
  have hs : 0 ≤ ∑' i, summand i := tsum_nonneg fun i => (summand_pos i).le
  have hC : 0 ≤ energyFactor s c a + 2 * B ^ 2 :=
    add_nonneg (energyFactor_nonneg _ _ _) (by positivity)
  refine ⟨(energyFactor s c a + 2 * B ^ 2) * (2 + (5 + ∑' i, summand i) * timeBudget s a),
    by positivity, fun d hd R => ?_⟩
  have h₁ := bandTotal_le (g := phaseEnergy d) (h := fun b => 1 / bandFreq b ^ 4)
    (E := sizeTT d ^ 2) R (einstein_band h hd)
  rw [mul_comm (sizeTT d ^ 2)] at h₁
  have h₂ := mul_le_mul (sum_bandFreq R) ((sizeTT_sq d).le.trans (comoving_bound hd))
    (sq_nonneg _) (by positivity)
  refine (h₁.trans (mul_le_mul_of_nonneg_left (add_le_add (phaseEnergy_total d R) h₂) hC)).trans_eq ?_
  ring

#print axioms einstein_sum
end ADM.Quantum.Osgood.Noise
