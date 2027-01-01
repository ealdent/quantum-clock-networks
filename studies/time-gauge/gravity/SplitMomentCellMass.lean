import SplitMomentCellScale

/-! # Uniform coefficient bounds including the gain from an isolated cell -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick SplitADM Cost
open Wave.Cube (Frequency side)
open Grid (gram)
open Cloud (S t Word)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

attribute [local irreducible] kinetic potential

variable {j : ℕ}

theorem side_le_t (j : ℕ) : (side j : ℝ) ≤ t j := by
  have h : (2:ℝ) ≤ side j := by exact_mod_cast (show 2 ≤ side j by unfold side; omega)
  apply Real.le_sqrt_of_sq_le
  rw [pow_succ,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

private theorem mass_reweight (P : CellBlock j) (hd : P.Degree 8) :
    mass (reweight j P) ≤ mass P * (t j)⁻¹ ^ 2 := by
  simp only [mass,reweight,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have ht := Cloud.t_pos j
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (t j)⁻¹ ^ 10 * t j ^ (P.w i).length)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ (t j)⁻¹ ^ 10 * t j ^ 8 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (Cloud.one_le_t j) (hd i hi)) (by positivity)
    _ = _ := by field_simp

private theorem damped_reweight (P : CellBlock j) :
    weighted (reweight j P) (damp j) = mass P * (t j)⁻¹ ^ 10 := by
  simp only [weighted,reweight,mass,damp,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have ht := Cloud.t_pos j
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (t j)⁻¹ ^ 10 * t j ^ (P.w i).length)]
  rw [mul_assoc,mul_assoc,←mul_pow,mul_inv_cancel₀ ht.ne',one_pow,mul_one]

private theorem damped_exact (P : CellBlock j) (h : P.On (fun l => l.length = 10)) :
    weighted P (damp j) = mass P * (t j)⁻¹ ^ 10 := by
  rw [weighted,mass,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : P.c i = 0
  · simp [he]
  rw [damp,h i hi he]

private theorem decay_arith (A N r : ℝ) (hA : 0 < A) (hN : 1 ≤ N) (he : r^2 = N^3/2) :
    A * N^2 * r⁻¹ ^ 10 ≤ 32*A / (N^3)^2 := by
  have hn := zero_lt_one.trans_le hN
  calc
    _ = (32*A / (N^3)^2) * (N^7)⁻¹ := by
      rw [inv_pow,show 10=2*5 by decide,pow_mul,he]
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hN))

/-- The same bound covers the kinetic term, the suppressed curvature term,
and the full block with or without a free factor at every letter. -/
structure CellBounds (B : ℝ) (j : ℕ) (x : CellSite j) : Prop where
  motion_mass : mass (motion j x) ≤ B
  curvature_mass : mass (curvature j x) ≤ B / (side j:ℝ)
  whole_mass : mass (whole j x) ≤ B
  damped_mass : weighted (whole j x) (damp j) ≤ B / (count (W.index j))^2

theorem cell_bounds : ∃ B : ℝ, 0 < B ∧ ∀ j (x : CellSite j), CellBounds B j x := by
  obtain ⟨A,hA,h⟩ := mass_bounds
  refine ⟨64*A,by positivity,fun j x => ?_⟩
  obtain ⟨hk,hp⟩ := h (W.index j) x
  change mass (motion j x) ≤ A at hk
  change mass (expand (W.index j) potential x) ≤ A * (side j:ℝ)^2 at hp
  have hN : (1:ℝ) ≤ side j := by exact_mod_cast (show 1 ≤ side j by unfold side; omega)
  have hn := zero_lt_one.trans_le hN
  have ht := Cloud.t_pos j
  have hr : t j ^ 2 = (side j:ℝ)^3/2 := Wave.Cube.siteScale_sq _
  have hb : mass (curvature j x) ≤ 2*A / (side j:ℝ) := by
    refine (mass_reweight _ (potential_degree x)).trans ?_
    calc
      _ ≤ A * (side j:ℝ)^2 * (t j)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = _ := by rw [inv_pow,hr]; field_simp
  refine ⟨by linarith,hb.trans (div_le_div_of_nonneg_right (by linarith) hn.le),?_,?_⟩
  · rw [whole,mass_plus]
    have hl := div_le_self (by positivity : 0 ≤ 2*A) hN
    linarith
  have hd : (motion j x).On (fun l => l.length = 10) :=
    (Peak.kinetic_support _ x).mono fun _ ha => ha.1
  rw [whole,weighted_plus,damped_exact _ hd,curvature,damped_reweight]
  have he : A * (side j:ℝ)^2 * (t j)⁻¹ ^ 10 ≤ 32*A / (count (W.index j))^2 :=
    decay_arith _ _ _ hA hN hr
  have ha := hk.trans (le_mul_of_one_le_right hA.le (one_le_pow₀ (n:=2) hN))
  refine (add_le_add ((mul_le_mul_of_nonneg_right ha (by positivity)).trans he)
    ((mul_le_mul_of_nonneg_right hp (by positivity)).trans he)).trans_eq ?_
  ring

#print axioms side_le_t
#print axioms cell_bounds
end ADM.Split.Moment
