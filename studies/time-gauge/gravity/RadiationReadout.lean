import RadiationModes

/-!
A single fixed projection distinguishes the physical clock from every auxiliary
time. The wavefunction is expressed relative to dx / n on the disjoint bands.
This is a coordinate representation of a one-particle wave, with no extra field.
-/

noncomputable section

open Set MeasureTheory
open scoped ComplexConjugate

namespace Radiation

abbrev Packet (n : ℕ) := Fin n → ℝ → ℂ

variable {n : ℕ}

def pairAt (u v : Packet n) (x : ℝ) : ℂ := (∑ j, conj (u j x) * v j x) / n

def overlap (u v : Packet n) : ℂ := ∫ x in (0:ℝ)..1, pairAt u v x

def mass (u : Packet n) : ℝ := ∫ x in (0:ℝ)..1, (∑ j, ‖u j x‖ ^ 2) / n

def reference (n : ℕ) (m : ℤ) : Packet n := fun j => mode (freq j m)

/-- Projection along the particular phase vector at each common offset. -/
def project (m : ℤ) (v : Packet n) : Packet n :=
  fun j x => reference n m j x * pairAt (reference n m) v x

def click (m : ℤ) (v : Packet n) : ℝ :=
  ∫ x in (0:ℝ)..1, ‖pairAt (reference n m) v x‖ ^ 2

lemma reference_unit (m : ℤ) (j : Fin n) (x : ℝ) : ‖reference n m j x‖ = 1 :=
  norm_mode _ _

lemma pair_self (hn : 0 < n) (m : ℤ) (x : ℝ) :
    pairAt (reference n m) (reference n m) x = 1 := by
  have hc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [pairAt, reference, modes_pair, hc]

theorem project_linear (m : ℤ) (u v : Packet n) (z : ℂ) :
    project m (fun j x => u j x + z * v j x) =
      fun j x => project m u j x + z * project m v j x := by
  funext i x
  simp only [project, pairAt, mul_add, Finset.sum_add_distrib]
  simp_rw [← mul_assoc, mul_comm _ z, mul_assoc z, ← Finset.mul_sum]
  ring

lemma pair_project (m : ℤ) (u v : Packet n) (x : ℝ) :
    pairAt u (project m v) x = pairAt u (reference n m) x * pairAt (reference n m) v x := by
  unfold project
  simp only [pairAt, ← mul_assoc, ← Finset.sum_mul]
  ring

lemma pair_symm (u v : Packet n) (x : ℝ) :
    conj (pairAt u v x) = pairAt v u x := by
  simp [pairAt, mul_comm]

theorem project_self_adjoint (m : ℤ) (u v : Packet n) (x : ℝ) :
    pairAt (project m u) v x = pairAt u (project m v) x := by
  rw [← pair_symm, pair_project, pair_project, map_mul, pair_symm, pair_symm, mul_comm]

theorem project_idempotent (hn : 0 < n) (m : ℤ) (v : Packet n) :
    project m (project m v) = project m v := by
  funext i x
  rw [project, pair_project, pair_self hn, one_mul]
  rfl

theorem click_is_mass (hn : 0 < n) (m : ℤ) (v : Packet n) :
    click m v = mass (project m v) := by
  have hr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  apply intervalIntegral.integral_congr
  intro x _
  simp only [project, norm_mul, reference_unit, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma mass_one (hn : 0 < n) (u : Packet n) (hu : ∀ j x, ‖u j x‖ = 1) :
    mass u = 1 := by
  have hr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [mass, hu, hr]

theorem physical_mass (hn : 0 < n) (t : ℝ) : mass (n := n) (physical t) = 1 :=
  mass_one hn _ fun _ _ => norm_phase _

theorem auxiliary_mass (hn : 0 < n) (T : ℝ) : mass (n := n) (auxiliary T) = 1 :=
  mass_one hn _ fun _ _ => norm_phase _

theorem physical_click (hn : 0 < n) (m : ℤ) :
    click m (n := n) (physical (tick n m)) = 1 := by
  unfold click
  calc
    _ = ∫ _ in (0:ℝ)..1, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro x hx
      have he : pairAt (reference n m) (physical (tick n m)) x =
          pairAt (reference n m) (reference n m) x := by
        simp only [pairAt, physical_mode _ m hx, reference]
      dsimp only
      rw [he, pair_self hn, norm_one, one_pow]
    _ = _ := by simp

lemma distinct_bands_at_tick {m : ℤ} (hm : m ≠ 0) :
    Function.Injective (fun j : Fin n => freq j m) := by
  intro i j h
  unfold freq at h
  exact Fin.ext (Int.ofNat_inj.mp (add_left_cancel (mul_left_cancel₀ hm h)))

lemma distinct_ticks_on_band (j : Fin n) : Function.Injective (freq j) := by
  intro m l h
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hp : (n : ℤ) + j.val ≠ 0 := by positivity
  exact mul_right_cancel₀ hp h

/-- An arbitrary common phase function cancels. The band phases may be independent. -/
theorem product_click (hn : 0 < n) {m : ℤ} (hm : m ≠ 0)
    (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ = 1) (b : ℝ → ℂ)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, ‖b x‖ = 1)
    (u : Packet n) (hu : ∀ j x, x ∈ Icc (0:ℝ) 1 → u j x = a j * b x) :
    click m u = 1 / n := by
  let q := fun j : Fin n => freq j m
  have hr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold click
  calc
    _ = ∫ x in (0:ℝ)..1, ‖series q a x‖ ^ 2 / (n : ℝ) ^ 2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro x hx
      have he : pairAt (reference n m) u x = series q a x * b x / n := by
        simp only [pairAt, reference, series, q, hu _ x hx, ← mul_assoc, ← Finset.sum_mul]
      dsimp only
      rw [he, norm_div, norm_mul, hb x hx, mul_one, Complex.norm_natCast, div_pow]
    _ = _ := by
      rw [intervalIntegral.integral_div, series_integral q (distinct_bands_at_tick hm)]
      simp only [ha, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      field_simp

/-- Exactly the same false-positive probability for *all* auxiliary readings T. -/
theorem auxiliary_click (hn : 0 < n) {m : ℤ} (hm : m ≠ 0) (T : ℝ) :
    click m (n := n) (auxiliary T) = 1 / n :=
  product_click hn hm (fun j => phase (T * base j)) (fun _ => norm_phase _)
    (fun x => phase (T * offset n x)) (fun _ _ => norm_phase _)
    (auxiliary T) (fun j _ hx => auxiliary_product T j hx)

/-- The same reference gives an orthonormal time record for all integer samples. -/
theorem tick_overlap (hn : 0 < n) (m l : ℤ) :
    overlap (n := n) (physical (tick n m)) (physical (tick n l)) =
      if l = m then 1 else 0 := by
  have hc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold overlap
  calc
    _ = ∫ x in (0:ℝ)..1, pairAt (reference n m) (reference n l) x := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro x hx
      simp only [pairAt, reference, physical_mode _ m hx, physical_mode _ l hx]
    _ = _ := by
      simp only [pairAt, reference]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_finset_sum]
      · simp_rw [modes_orthogonal, (distinct_ticks_on_band _).eq_iff]
        by_cases h : l = m <;> simp [h, hc]
      · intro i _
        exact ((mode_continuous _).star.mul (mode_continuous _)).intervalIntegrable _ _

theorem common_start : (physical 0 : Packet n) = auxiliary 0 := by
  funext j x
  simp [physical, auxiliary]

lemma energy_continuous (j : Fin n) : ContinuousOn (energy j) (Icc (0:ℝ) 1) := by
  unfold energy
  refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
  · unfold slope
    fun_prop
  · intro x hx
    exact (mul_pos (carrier_pos j) (slope_pos (size_bound j) hx)).ne'

lemma auxiliary_continuous (j : Fin n) (T : ℝ) :
    ContinuousOn (auxiliary T j) (Icc (0:ℝ) 1) := by
  have he := energy_continuous j
  unfold auxiliary phase
  fun_prop

/-- A rank-one test onto the target time sample has false-positive probability at most 1/n. -/
theorem auxiliary_fidelity (hn : 0 < n) {m : ℤ} (hm : m ≠ 0) (T : ℝ) :
    ‖overlap (n := n) (physical (tick n m)) (auxiliary T)‖ ^ 2 ≤ 1 / (n : ℝ) := by
  have he : overlap (n := n) (physical (tick n m)) (auxiliary T) =
      overlap (reference n m) (auxiliary T) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    simp only [pairAt, reference, physical_mode _ m hx]
  rw [he, ← auxiliary_click hn hm T]
  apply mean_sq_le
  apply ContinuousOn.div_const
  apply continuousOn_finset_sum
  intro j _
  exact ((mode_continuous _).star.continuousOn).mul (auxiliary_continuous j T)

end Radiation

#print axioms Radiation.project_linear
#print axioms Radiation.project_self_adjoint
#print axioms Radiation.project_idempotent
#print axioms Radiation.click_is_mass
#print axioms Radiation.physical_mass
#print axioms Radiation.auxiliary_mass
#print axioms Radiation.physical_click
#print axioms Radiation.product_click
#print axioms Radiation.auxiliary_click
#print axioms Radiation.tick_overlap
#print axioms Radiation.auxiliary_fidelity
