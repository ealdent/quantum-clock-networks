import Manyheavy

/- **A wave packet that moves along a path.**

The wave `c exp (- i K (A + p x + x N x / 2)) cut`, at the distance `x` from a middle that moves, with all its slopes. The cut makes it zero outside a bounded set. It is exactly one near the middle, so there it changes nothing (`cut_near`).

**What is proved.** If the middle moves by Hamilton's equations and the width `N` by the equation that belongs to them, then what the wave does not follow is only the part of the potential beyond its second slope, and what the cut adds at the edge (`rest_is`). This is exact. Packets of this kind are due to Heller and to Hagedorn. -/
namespace Movingwave
open MeasureTheory Set Topology Function Manyheavy

/-! ### A cut that is smooth enough -/

/-- The third power of the positive part. -/
theorem cube_moves (u : ℝ) : HasDerivAt (fun u : ℝ => max u 0 ^ 3) (3 * max u 0 ^ 2) u := by
  rcases lt_trichotomy u 0 with h | h | h
  · rw [max_eq_right h.le]
    refine ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [gt_mem_nhds h] with v hv
    rw [max_eq_right (le_of_lt hv)]
    ring
  · subst h
    rw [max_self]
    have : HasDerivAt (fun u : ℝ => max u 0 ^ 3) 0 0 := by
      rw [hasDerivAt_iff_isLittleO]
      refine Asymptotics.IsBigO.trans_isLittleO (g := fun v : ℝ => v ^ 3) (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun v => ?_)) ?_
      · simp only [max_self, sub_zero, smul_zero, one_mul]
        rw [zero_pow (by norm_num), sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 3
        rw [abs_of_nonneg (le_max_right v 0)]
        exact max_le (le_abs_self v) (abs_nonneg v)
      · simp only [sub_zero]
        exact Asymptotics.isLittleO_pow_id (by norm_num)
    simpa using this
  · rw [max_eq_left h.le]
    refine ((hasDerivAt_id u).pow 3 |>.congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [lt_mem_nhds h] with v hv
    rw [max_eq_left (le_of_lt hv)]
    rfl

/-- The second power of the positive part. -/
theorem square_moves (u : ℝ) : HasDerivAt (fun u : ℝ => max u 0 ^ 2) (2 * max u 0) u := by
  rcases lt_trichotomy u 0 with h | h | h
  · rw [max_eq_right h.le]
    refine ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [gt_mem_nhds h] with v hv
    rw [max_eq_right (le_of_lt hv)]
    ring
  · subst h
    rw [max_self]
    have : HasDerivAt (fun u : ℝ => max u 0 ^ 2) 0 0 := by
      rw [hasDerivAt_iff_isLittleO]
      refine Asymptotics.IsBigO.trans_isLittleO (g := fun v : ℝ => v ^ 2) (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun v => ?_)) ?_
      · simp only [max_self, sub_zero, smul_zero, one_mul]
        rw [zero_pow (by norm_num), sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [abs_of_nonneg (le_max_right v 0)]
        exact max_le (le_abs_self v) (abs_nonneg v)
      · simp only [sub_zero]
        exact Asymptotics.isLittleO_pow_id (by norm_num)
    simpa using this
  · rw [max_eq_left h.le]
    refine ((hasDerivAt_id u).pow 2 |>.congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [lt_mem_nhds h] with v hv
    rw [max_eq_left (le_of_lt hv)]
    rfl

/-- How far outside the middle part a squared distance `r` is: zero up to `R² / 2`, one at `R²`. -/
noncomputable def rim (R r : ℝ) : ℝ := max (2 * r / R ^ 2 - 1) 0
/-- The cut: exactly one in the middle, zero where the squared distance `r` is above `R²`. -/
noncomputable def cut (R r : ℝ) : ℝ := max (1 - rim R r ^ 3) 0 ^ 3
/-- Its slope. -/
noncomputable def cut₁ (R r : ℝ) : ℝ := -(18 / R ^ 2) * (max (1 - rim R r ^ 3) 0 ^ 2 * rim R r ^ 2)
/-- Its second slope. -/
noncomputable def cut₂ (R r : ℝ) : ℝ := 216 / R ^ 4 * (max (1 - rim R r ^ 3) 0 * rim R r ^ 4) - 72 / R ^ 4 * (max (1 - rim R r ^ 3) 0 ^ 2 * rim R r)

theorem rim_line (R r : ℝ) : HasDerivAt (fun r : ℝ => 2 * r / R ^ 2 - 1) (2 / R ^ 2) r :=
  ((((hasDerivAt_id r).const_mul 2).div_const (R ^ 2)).sub_const 1).congr_deriv (by rw [mul_one])

theorem rim_cube (R r : ℝ) : HasDerivAt (fun r => 1 - rim R r ^ 3) (-(3 * rim R r ^ 2 * (2 / R ^ 2))) r :=
  (HasDerivAt.comp r (h₂ := fun u : ℝ => max u 0 ^ 3) (cube_moves (2 * r / R ^ 2 - 1)) (rim_line R r)).const_sub 1

theorem cut_moves (R r : ℝ) : HasDerivAt (cut R) (cut₁ R r) r := by
  refine ((cube_moves (1 - rim R r ^ 3)).comp r (rim_cube R r)).congr_deriv ?_
  rw [cut₁]
  ring

theorem cut₁_moves (R r : ℝ) : HasDerivAt (cut₁ R) (cut₂ R r) r := by
  have a := (square_moves (1 - rim R r ^ 3)).comp r (rim_cube R r)
  have b : HasDerivAt (fun r => rim R r ^ 2) (2 * rim R r * (2 / R ^ 2)) r := HasDerivAt.comp r (h₂ := fun u : ℝ => max u 0 ^ 2) (square_moves (2 * r / R ^ 2 - 1)) (rim_line R r)
  refine ((a.mul b).const_mul (-(18 / R ^ 2))).congr_deriv ?_
  simp only [cut₂, comp_apply]
  ring

theorem cut_cont (R : ℝ) : Continuous (cut R) := by unfold cut rim; fun_prop
theorem cut₁_cont (R : ℝ) : Continuous (cut₁ R) := by unfold cut₁ rim; fun_prop
theorem cut₂_cont (R : ℝ) : Continuous (cut₂ R) := by unfold cut₂ rim; fun_prop

/-- Far away the cut and its slopes are zero. -/
theorem cut_far {R r : ℝ} (R0 : 0 < R) (far : R ^ 2 ≤ r) : cut R r = 0 ∧ cut₁ R r = 0 ∧ cut₂ R r = 0 := by
  have o : 1 ≤ rim R r := le_max_of_le_left (by
    have : 2 ≤ 2 * r / R ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith)
  have z : max (1 - rim R r ^ 3) 0 = 0 := max_eq_right (by linarith [one_le_pow₀ o (n := 3)])
  refine ⟨?_, ?_, ?_⟩ <;> simp [cut, cut₁, cut₂, z]

/-- **Near the middle the cut is exactly one**, and its slopes are zero. -/
theorem cut_near {R r : ℝ} (R0 : 0 < R) (near : r ≤ R ^ 2 / 2) : cut R r = 1 ∧ cut₁ R r = 0 ∧ cut₂ R r = 0 := by
  have z : rim R r = 0 := max_eq_right (by rw [sub_nonpos, div_le_one (by positivity)]; linarith)
  refine ⟨?_, ?_, ?_⟩ <;> simp [cut, cut₁, cut₂, z]

/-- The cut and its slopes are bounded. -/
theorem cut_le (R r : ℝ) : |cut R r| ≤ 1 ∧ |cut₁ R r| ≤ 18 / R ^ 2 ∧ |cut₂ R r| ≤ 288 / R ^ 4 := by
  have v0 : 0 ≤ rim R r := le_max_right _ _
  obtain ⟨v, hv⟩ : ∃ v, v = rim R r := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = max (1 - v ^ 3) 0 := ⟨_, rfl⟩
  rw [← hv] at v0
  have w0 : 0 ≤ w := by rw [hw]; exact le_max_right _ _
  have w1 : w ≤ 1 := by rw [hw]; exact max_le (by linarith [pow_nonneg v0 3]) zero_le_one
  have both : ∀ a b : ℕ, w ^ (a + 1) * v ^ b ≤ 1 := fun a b => by
    rcases le_total v 1 with h | h
    · exact mul_le_one₀ (pow_le_one₀ w0 w1) (pow_nonneg v0 b) (pow_le_one₀ v0 h)
    · have : w = 0 := by rw [hw]; exact max_eq_right (by linarith [one_le_pow₀ h (n := 3)])
      rw [this, zero_pow (Nat.succ_ne_zero a), zero_mul]
      exact zero_le_one
  have R2 : 0 ≤ 18 / R ^ 2 := by positivity
  have R4 : 0 ≤ 1 / R ^ 4 := by positivity
  rw [cut, cut₁, cut₂, ← hv, ← hw]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ w0 w1
  · rw [abs_mul, abs_neg, abs_of_nonneg R2, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right R2 (both 1 2)
  · have a : |w * v ^ 4| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; simpa using both 0 4
    have b : |w ^ 2 * v| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; simpa using both 1 1
    calc |216 / R ^ 4 * (w * v ^ 4) - 72 / R ^ 4 * (w ^ 2 * v)| ≤ |216 / R ^ 4 * (w * v ^ 4)| + |72 / R ^ 4 * (w ^ 2 * v)| := abs_sub _ _
      _ = 216 * (1 / R ^ 4) * |w * v ^ 4| + 72 * (1 / R ^ 4) * |w ^ 2 * v| := by
        rw [abs_mul (216 / R ^ 4), abs_mul (72 / R ^ 4), abs_of_nonneg (by positivity : 0 ≤ 216 / R ^ 4), abs_of_nonneg (by positivity : 0 ≤ 72 / R ^ 4)]
        ring
      _ ≤ 216 * (1 / R ^ 4) * 1 + 72 * (1 / R ^ 4) * 1 := by gcongr
      _ = _ := by ring

/-! ### The phase -/

variable {ι : Type*} [Fintype ι]

/-- What the widths `N` make of a distance `x`. -/
noncomputable def bend (N : ι → ι → ℂ) (x : ι → ℝ) (i : ι) : ℂ := ∑ j, N i j * x j
/-- The phase of the wave at the distance `x` from its middle. -/
noncomputable def phase (A : ℝ) (p : ι → ℝ) (N : ι → ι → ℂ) (x : ι → ℝ) : ℂ := A + ∑ i, (p i : ℂ) * x i + 1 / 2 * ∑ i, (x i : ℂ) * bend N x i
/-- The squared distance. -/
noncomputable def far (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

theorem bend_moves {N : ℝ → ι → ι → ℂ} {N' : ι → ι → ℂ} {x : ℝ → ι → ℝ} {y : ι → ℝ} {t : ℝ} (dN : ∀ i j, HasDerivAt (fun t => N t i j) (N' i j) t) (dx : ∀ i, HasDerivAt (fun t => x t i) (y i) t) (i : ι) :
    HasDerivAt (fun t => bend (N t) (x t) i) (bend N' (x t) i + bend (N t) y i) t := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (dN i j).mul (dx j).ofReal_comp
  refine this.congr_deriv ?_
  rw [bend, bend, ← Finset.sum_add_distrib]

/-- Widths that are symmetric can be moved from one side to the other. -/
theorem other_side {N : ι → ι → ℂ} (even : ∀ i j, N i j = N j i) (x y : ι → ℝ) : ∑ i, (x i : ℂ) * bend N y i = ∑ i, (y i : ℂ) * bend N x i := by
  simp only [bend, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [even j i]; ring

/-- **How the phase changes** if everything in it changes. -/
theorem phase_moves {A : ℝ → ℝ} {A' : ℝ} {p : ℝ → ι → ℝ} {p' : ι → ℝ} {N : ℝ → ι → ι → ℂ} {N' : ι → ι → ℂ} {x : ℝ → ι → ℝ} {y : ι → ℝ} {t : ℝ} (even : ∀ i j, N t i j = N t j i)
    (dA : HasDerivAt A A' t) (dp : ∀ i, HasDerivAt (fun t => p t i) (p' i) t) (dN : ∀ i j, HasDerivAt (fun t => N t i j) (N' i j) t) (dx : ∀ i, HasDerivAt (fun t => x t i) (y i) t) :
    HasDerivAt (fun t => phase (A t) (p t) (N t) (x t)) (A' + ∑ i, ((p' i : ℂ) * x t i + p t i * y i) + ∑ i, (y i : ℂ) * bend (N t) (x t) i + 1 / 2 * ∑ i, (x t i : ℂ) * bend N' (x t) i) t := by
  have a := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (dp i).ofReal_comp.mul (dx i).ofReal_comp
  have b := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (dx i).ofReal_comp.mul (bend_moves dN dx i)
  refine ((dA.ofReal_comp.add a).add (b.const_mul (1 / 2))).congr_deriv ?_
  simp only [Finset.sum_add_distrib, mul_add]
  rw [other_side even (x t) y]
  ring

theorem far_moves {x : ℝ → ι → ℝ} {y : ι → ℝ} {t : ℝ} (dx : ∀ i, HasDerivAt (fun t => x t i) (y i) t) : HasDerivAt (fun t => far (x t)) (2 * ∑ i, x t i * y i) t := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (dx i).pow 2
  refine this.congr_deriv ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

/-- A phase times any factor: the slope. -/
theorem exp_moves {K : ℝ} {θ g : ℝ → ℂ} {θ' g' : ℂ} {t : ℝ} (dθ : HasDerivAt θ θ' t) (dg : HasDerivAt g g' t) :
    HasDerivAt (fun t => Complex.exp (-(Complex.I * K * θ t)) * g t) (Complex.exp (-(Complex.I * K * θ t)) * (-(Complex.I * K * θ') * g t + g')) t := by
  have a : HasDerivAt (fun t => Complex.exp (-(Complex.I * K * θ t))) (Complex.exp (-(Complex.I * K * θ t)) * -(Complex.I * K * θ')) t := (dθ.const_mul (Complex.I * K)).neg.cexp
  refine (a.mul dg).congr_deriv ?_
  ring

/-! ### The wave -/

/-- **The wave one looks with**, at the distance `x` from its middle: a number, a phase and a cut. -/
noncomputable def wave (K R : ℝ) (c : ℂ) (A : ℝ) (p : ι → ℝ) (N : ι → ι → ℂ) (x : ι → ℝ) : ℂ := c * (Complex.exp (-(Complex.I * K * phase A p N x)) * (cut R (far x) : ℂ))
/-- What stands behind the phase in the slope in the direction `i`. -/
noncomputable def side (K R : ℝ) (p : ι → ℝ) (N : ι → ι → ℂ) (x : ι → ℝ) (i : ι) : ℂ := -(Complex.I * K * (p i + bend N x i)) * (cut R (far x) : ℂ) + (cut₁ R (far x) * (2 * x i) : ℝ)
/-- The slope in the direction `i`. -/
noncomputable def wave₁ (K R : ℝ) (c : ℂ) (A : ℝ) (p : ι → ℝ) (N : ι → ι → ℂ) (i : ι) (x : ι → ℝ) : ℂ := c * (Complex.exp (-(Complex.I * K * phase A p N x)) * side K R p N x i)
/-- What stands behind the phase in the second slope, apart from what the phase gives. -/
noncomputable def side₁ (K R : ℝ) (p : ι → ℝ) (N : ι → ι → ℂ) (x : ι → ℝ) (i : ι) : ℂ :=
  -(Complex.I * K * N i i) * (cut R (far x) : ℂ) + -(Complex.I * K * (p i + bend N x i)) * (cut₁ R (far x) * (2 * x i) : ℝ) + (cut₂ R (far x) * (2 * x i) * (2 * x i) + cut₁ R (far x) * 2 : ℝ)
/-- The second slope in the direction `i`. -/
noncomputable def wave₂ (K R : ℝ) (c : ℂ) (A : ℝ) (p : ι → ℝ) (N : ι → ι → ℂ) (i : ι) (x : ι → ℝ) : ℂ :=
  c * (Complex.exp (-(Complex.I * K * phase A p N x)) * (-(Complex.I * K * (p i + bend N x i)) * side K R p N x i + side₁ K R p N x i))
/-- The slope of the phase if the middle moves with the speed `v`. -/
noncomputable def turns (A' : ℝ) (p p' v : ι → ℝ) (N N' : ι → ι → ℂ) (x : ι → ℝ) : ℂ := A' + ∑ i, ((p' i : ℂ) * x i - p i * v i) - ∑ i, (v i : ℂ) * bend N x i + 1 / 2 * ∑ i, (x i : ℂ) * bend N' x i
/-- The slope of the wave along its path. -/
noncomputable def wave' (K R : ℝ) (c γ : ℂ) (A A' : ℝ) (p p' v : ι → ℝ) (N N' : ι → ι → ℂ) (x : ι → ℝ) : ℂ :=
  c * (Complex.exp (-(Complex.I * K * phase A p N x)) * (γ * (cut R (far x) : ℂ) + -(Complex.I * K * turns A' p p' v N N' x) * (cut R (far x) : ℂ) + (cut₁ R (far x) * (-(2 * ∑ i, x i * v i)) : ℝ)))

section
variable [DecidableEq ι]

/-- One step in the direction `i`. -/
def along (i : ι) : ι → ℝ := Pi.single i 1

omit [Fintype ι] in
theorem along_self (i : ι) : along i i = 1 := by simp [along]

omit [Fintype ι] in
theorem along_other {i j : ι} (h : j ≠ i) : along i j = 0 := by simp [along, h]

omit [Fintype ι] in
/-- Going one step in the direction `i`. -/
theorem step (q z : ι → ℝ) (i j : ι) : HasDerivAt (fun t : ℝ => (q + t • along i - z) j) (along i j) 0 := by
  have := (((hasDerivAt_id (0 : ℝ)).mul_const (along i j)).const_add (q j)).sub_const (z j)
  simpa using this

/-- In a sum with one step in the direction `i` only one thing is left. -/
theorem only (g : ι → ℂ) (i : ι) : ∑ j, ((along i j : ℝ) : ℂ) * g j = g i := by
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [along_other hj]) fun h => absurd (Finset.mem_univ i) h]
  simp [along_self]

/-- The slope of the phase in one direction. -/
theorem phase_side {A : ℝ} {p : ι → ℝ} {N : ι → ι → ℂ} (even : ∀ i j, N i j = N j i) (q z : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ => phase A p N (q + t • along i - z)) (p i + bend N (q - z) i) 0 := by
  have := phase_moves (A := fun _ => A) (p := fun _ => p) (N := fun _ => N) (t := 0) even (hasDerivAt_const _ _) (fun i => hasDerivAt_const _ _) (fun i j => hasDerivAt_const _ _) fun j => step q z i j
  refine this.congr_deriv ?_
  simp only [zero_smul, add_zero, Complex.ofReal_zero, zero_mul, zero_add, only]
  have z1 : ∀ j, bend (fun _ _ => (0 : ℂ)) (q - z) j = 0 := fun j => by simp [bend]
  have z2 : ∑ j, (p j : ℂ) * ((along i j : ℝ) : ℂ) = p i := by
    rw [← only (fun j => (p j : ℂ)) i]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [z2]
  simp [z1]

theorem far_side (q z : ι → ℝ) (i : ι) : HasDerivAt (fun t : ℝ => far (q + t • along i - z)) (2 * (q - z) i) 0 := by
  refine (far_moves fun j => step q z i j).congr_deriv ?_
  simp only [zero_smul, add_zero]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [along_other hj]) fun h => absurd (Finset.mem_univ i) h]
  simp [along_self]

theorem bend_side (N : ι → ι → ℂ) (q z : ι → ℝ) (i : ι) : HasDerivAt (fun t : ℝ => bend N (q + t • along i - z) i) (N i i) 0 := by
  have := bend_moves (N := fun _ => N) (N' := fun _ _ => 0) (t := 0) (fun i j => hasDerivAt_const _ _) (fun j => step q z i j) i
  refine this.congr_deriv ?_
  have a : bend N (along i) i = N i i := by
    rw [bend, ← only (fun j => N i j) i]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [a]
  simp [bend]

/-- **The slope of the wave in each direction.** -/
theorem wave_side (K R : ℝ) (c : ℂ) {A : ℝ} {p : ι → ℝ} {N : ι → ι → ℂ} (even : ∀ i j, N i j = N j i) (z : ι → ℝ) (i : ι) :
    Slope (along i) (fun q => wave K R c A p N (q - z)) fun q => wave₁ K R c A p N i (q - z) := fun q => by
  have a := (cut_moves R (far (q + (0 : ℝ) • along i - z))).comp (0 : ℝ) (far_side q z i)
  have b := (exp_moves (K := K) (phase_side (A := A) (p := p) even q z i) a.ofReal_comp).const_mul c
  refine b.congr_deriv ?_
  simp only [zero_smul, add_zero, comp_apply, wave₁, side]

/-- **The second slope of the wave in each direction.** -/
theorem wave₁_side (K R : ℝ) (c : ℂ) {A : ℝ} {p : ι → ℝ} {N : ι → ι → ℂ} (even : ∀ i j, N i j = N j i) (z : ι → ℝ) (i : ι) :
    Slope (along i) (fun q => wave₁ K R c A p N i (q - z)) fun q => wave₂ K R c A p N i (q - z) := fun q => by
  have f := far_side q z i
  have a := (cut_moves R (far (q + (0 : ℝ) • along i - z))).comp (0 : ℝ) f
  have a₁ := (cut₁_moves R (far (q + (0 : ℝ) • along i - z))).comp (0 : ℝ) f
  have x : HasDerivAt (fun t : ℝ => 2 * (q + t • along i - z) i) 2 0 := ((step q z i i).const_mul 2).congr_deriv (by rw [along_self, mul_one])
  have s := ((((bend_side N q z i).const_add (p i : ℂ)).const_mul (Complex.I * K)).neg.mul a.ofReal_comp).add (a₁.mul x).ofReal_comp
  have b := (exp_moves (K := K) (phase_side (A := A) (p := p) even q z i) s).const_mul c
  refine b.congr_deriv ?_
  simp only [zero_smul, add_zero, comp_apply, wave₂, side, side₁, Pi.mul_apply, Pi.neg_apply, Pi.add_apply]
end

/-- **The slope of the wave along its path.** -/
theorem wave_moves {K R : ℝ} {c : ℝ → ℂ} {γ : ℂ} {A : ℝ → ℝ} {A' : ℝ} {p : ℝ → ι → ℝ} {p' : ι → ℝ} {N : ℝ → ι → ι → ℂ} {N' : ι → ι → ℂ} {q₀ : ℝ → ι → ℝ} {v : ι → ℝ} {s : ℝ} (even : ∀ i j, N s i j = N s j i)
    (dc : HasDerivAt c (γ * c s) s) (dA : HasDerivAt A A' s) (dp : ∀ i, HasDerivAt (fun t => p t i) (p' i) s) (dN : ∀ i j, HasDerivAt (fun t => N t i j) (N' i j) s) (dq : ∀ i, HasDerivAt (fun t => q₀ t i) (v i) s) (q : ι → ℝ) :
    HasDerivAt (fun s => wave K R (c s) (A s) (p s) (N s) (q - q₀ s)) (wave' K R (c s) γ (A s) A' (p s) p' v (N s) N' (q - q₀ s)) s := by
  have x : ∀ i, HasDerivAt (fun t => (q - q₀ t) i) (-v i) s := fun i => (dq i).const_sub (q i)
  have f := far_moves x
  have a := (cut_moves R (far (q - q₀ s))).comp s f
  have b := dc.mul (exp_moves (K := K) (phase_moves even dA dp dN x) a.ofReal_comp)
  refine b.congr_deriv ?_
  have e : (A' : ℂ) + ∑ i, ((p' i : ℂ) * (q - q₀ s) i + p s i * (-v i : ℝ)) + ∑ i, ((-v i : ℝ) : ℂ) * bend (N s) (q - q₀ s) i + 1 / 2 * ∑ i, ((q - q₀ s) i : ℂ) * bend N' (q - q₀ s) i = turns A' (p s) p' v (N s) N' (q - q₀ s) := by
    have e1 : ∑ i, ((p' i : ℂ) * (q - q₀ s) i + p s i * (-v i : ℝ)) = ∑ i, ((p' i : ℂ) * (q - q₀ s) i - p s i * v i) := Finset.sum_congr rfl fun i _ => by push_cast; ring
    have e2 : ∑ i, ((-v i : ℝ) : ℂ) * bend (N s) (q - q₀ s) i = -∑ i, (v i : ℂ) * bend (N s) (q - q₀ s) i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [turns, e1, e2]
    ring
  have g : 2 * ∑ i, (q - q₀ s) i * -v i = -(2 * ∑ i, (q - q₀ s) i * v i) := by
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  rw [e, g]
  simp only [comp_apply, wave']
  push_cast
  ring

/-! ### What the wave does not follow -/

/-- The part of the potential that is left if its value, its slope and its bend at the middle are taken away. -/
noncomputable def left (V V₀ : ℝ) (V₁ : ι → ℝ) (J : ι → ι → ℝ) (x : ι → ℝ) : ℝ := V - V₀ - ∑ i, V₁ i * x i - ∑ i, x i * ∑ j, J i j * x j

/-- **The second slopes of the wave added up with the signs of the metric.** -/
theorem sum_wave₂ {R : ℝ} {c : ℂ} {A : ℝ} (K : ℝ) (η p : ι → ℝ) (N : ι → ι → ℂ) (x : ι → ℝ) :
    ∑ i, (η i : ℂ) * wave₂ K R c A p N i x = c * (Complex.exp (-(Complex.I * K * phase A p N x)) * (-(K : ℂ) ^ 2 * (cut R (far x) : ℂ) * (∑ i, (η i : ℂ) * (p i : ℂ) ^ 2 + 2 * ∑ i, (η i : ℂ) * p i * bend N x i + ∑ i, (η i : ℂ) * bend N x i ^ 2)
      - Complex.I * K * (cut R (far x) : ℂ) * ∑ i, (η i : ℂ) * N i i - 4 * Complex.I * K * (cut₁ R (far x) : ℂ) * (∑ i, (η i : ℂ) * p i * x i + ∑ i, (η i : ℂ) * x i * bend N x i) + ∑ i, (η i : ℂ) * (4 * (cut₂ R (far x) : ℂ) * (x i : ℂ) ^ 2 + 2 * (cut₁ R (far x) : ℂ)))) := by
  obtain ⟨E, hE⟩ : ∃ E, E = Complex.exp (-(Complex.I * K * phase A p N x)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ι → ℂ, b = bend N x := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, β = (cut R (far x) : ℂ) := ⟨_, rfl⟩
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : ℂ, β₁ = (cut₁ R (far x) : ℂ) := ⟨_, rfl⟩
  obtain ⟨β₂, hβ₂⟩ : ∃ β₂ : ℂ, β₂ = (cut₂ R (far x) : ℂ) := ⟨_, rfl⟩
  simp only [wave₂, side, side₁, ← hE, ← hb, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rw [← hβ, ← hβ₁, ← hβ₂]
  linear_combination (c * E * η i * β * K ^ 2 * (p i + b i) ^ 2) * Complex.I_sq

/-- **What the wave does not follow**, if its middle moves by Hamilton's equations and its width by the equation that goes with them. Only the part of the potential beyond its bend is left, and what the cut does. -/
theorem rest_is {K R : ℝ} (K0 : K ≠ 0) {c : ℂ} {A V V₀ : ℝ} {η p V₁ : ι → ℝ} {N : ι → ι → ℂ} {J : ι → ι → ℝ} (even : ∀ i j, N i j = N j i) (x : ι → ℝ) :
    wave' K R c (-(1 / 2) * ∑ i, (η i : ℂ) * N i i) A (1 / 2 * ∑ i, η i * p i ^ 2 - 1 / 2 * V₀) p (fun i => -(1 / 2) * V₁ i) (fun i => η i * p i) N (fun i j => -(∑ k, N i k * η k * N k j) - J i j) x
      + Complex.I / (2 * K) * ∑ i, (η i : ℂ) * wave₂ K R c A p N i x - Complex.I * K / 2 * (V : ℂ) * wave K R c A p N x
    = c * (Complex.exp (-(Complex.I * K * phase A p N x)) * (-(Complex.I * K / 2) * (left V V₀ V₁ J x : ℂ) * (cut R (far x) : ℂ) + 2 * (cut₁ R (far x) : ℂ) * ∑ i, (η i : ℂ) * x i * bend N x i
      + Complex.I / (2 * K) * ∑ i, (η i : ℂ) * (4 * (cut₂ R (far x) : ℂ) * (x i : ℂ) ^ 2 + 2 * (cut₁ R (far x) : ℂ)))) := by
  have K1 : (K : ℂ) ≠ 0 := by exact_mod_cast K0
  obtain ⟨E, hE⟩ : ∃ E, E = Complex.exp (-(Complex.I * K * phase A p N x)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ι → ℂ, b = bend N x := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, β = (cut R (far x) : ℂ) := ⟨_, rfl⟩
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : ℂ, β₁ = (cut₁ R (far x) : ℂ) := ⟨_, rfl⟩
  obtain ⟨β₂, hβ₂⟩ : ∃ β₂ : ℂ, β₂ = (cut₂ R (far x) : ℂ) := ⟨_, rfl⟩
  have inner : ∑ i, (x i : ℂ) * bend (fun i j => -(∑ k, N i k * η k * N k j) - J i j) x i = -(∑ i, (η i : ℂ) * b i ^ 2) - ∑ i, (x i : ℂ) * ∑ j, (J i j : ℂ) * x j := by
    have one : ∀ i, bend (fun i j => -(∑ k, N i k * η k * N k j) - J i j) x i = -(∑ k, N i k * (η k * b k)) - ∑ j, (J i j : ℂ) * x j := fun i => by
      simp only [bend, sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hb]
      congr 2
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [one, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 2
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (η k : ℂ) * b k ^ 2 = (η k * b k) * b k := by ring
    rw [this]
    nth_rewrite 2 [hb]
    rw [bend, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [even k i]; ring
  have sum2 := sum_wave₂ (R := R) (c := c) (A := A) K η p N x
  rw [← hE, ← hb, ← hβ, ← hβ₁, ← hβ₂] at sum2
  have l : (left V V₀ V₁ J x : ℂ) = V - V₀ - ∑ i, (V₁ i : ℂ) * x i - ∑ i, (x i : ℂ) * ∑ j, (J i j : ℂ) * x j := by rw [left]; push_cast; ring
  have t : turns (1 / 2 * ∑ i, η i * p i ^ 2 - 1 / 2 * V₀) p (fun i => -(1 / 2) * V₁ i) (fun i => η i * p i) N (fun i j => -(∑ k, N i k * η k * N k j) - J i j) x
      = -(1 / 2) * ∑ i, (η i : ℂ) * (p i : ℂ) ^ 2 - 1 / 2 * V₀ - 1 / 2 * ∑ i, (V₁ i : ℂ) * x i - ∑ i, (η i : ℂ) * p i * b i - 1 / 2 * ∑ i, (η i : ℂ) * b i ^ 2 - 1 / 2 * ∑ i, (x i : ℂ) * ∑ j, (J i j : ℂ) * x j := by
    have a : ∑ i, (((-(1 / 2) * V₁ i : ℝ) : ℂ) * x i - p i * ((η i * p i : ℝ) : ℂ)) = -(1 / 2) * ∑ i, (V₁ i : ℂ) * x i - ∑ i, (η i : ℂ) * (p i : ℂ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    have b' : ∑ i, ((η i * p i : ℝ) : ℂ) * bend N x i = ∑ i, (η i : ℂ) * p i * b i := Finset.sum_congr rfl fun i _ => by rw [hb]; push_cast; ring
    rw [turns, inner, a, b']
    push_cast
    ring
  have v : ((cut₁ R (far x) * (-(2 * ∑ i, x i * (η i * p i))) : ℝ) : ℂ) = -(2 * β₁ * ∑ i, (η i : ℂ) * p i * x i) := by
    have : ∑ i, (x i : ℂ) * ((η i : ℂ) * p i) = ∑ i, (η i : ℂ) * p i * x i := Finset.sum_congr rfl fun i _ => by ring
    push_cast
    rw [this, ← hβ₁]
    ring
  rw [sum2, wave', wave, t, v, l, ← hE, ← hb, ← hβ, ← hβ₁, ← hβ₂]
  obtain ⟨S1, h1⟩ : ∃ z, z = ∑ i, (η i : ℂ) * (p i : ℂ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨S2, h2⟩ : ∃ z, z = ∑ i, (η i : ℂ) * p i * b i := ⟨_, rfl⟩
  obtain ⟨S3, h3⟩ : ∃ z, z = ∑ i, (η i : ℂ) * b i ^ 2 := ⟨_, rfl⟩
  obtain ⟨S4, h4⟩ : ∃ z, z = ∑ i, (η i : ℂ) * N i i := ⟨_, rfl⟩
  obtain ⟨S5, h5⟩ : ∃ z, z = ∑ i, (η i : ℂ) * p i * x i := ⟨_, rfl⟩
  obtain ⟨S6, h6⟩ : ∃ z, z = ∑ i, (η i : ℂ) * x i * b i := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ z, z = ∑ i, (η i : ℂ) * (4 * β₂ * (x i : ℂ) ^ 2 + 2 * β₁) := ⟨_, rfl⟩
  obtain ⟨S7, h7⟩ : ∃ z, z = ∑ i, (V₁ i : ℂ) * x i := ⟨_, rfl⟩
  obtain ⟨S8, h8⟩ : ∃ z, z = ∑ i, (x i : ℂ) * ∑ j, (J i j : ℂ) * x j := ⟨_, rfl⟩
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← hZ, ← h7, ← h8]
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = (K : ℂ)⁻¹ := ⟨_, rfl⟩
  have Ku : (K : ℂ) * u = 1 := by rw [hu, mul_inv_cancel₀ K1]
  have d : Complex.I / (2 * K) = Complex.I * u / 2 := by rw [hu]; field_simp
  rw [d]
  linear_combination (c * E * (-(1 / 2) * β * S4 - 2 * β₁ * (S5 + S6))) * Complex.I_sq + (c * E * (-(1 / 2) * Complex.I * K * β * (S1 + 2 * S2 + S3) - 1 / 2 * Complex.I ^ 2 * β * S4 - 2 * Complex.I ^ 2 * β₁ * (S5 + S6))) * Ku

#print axioms cube_moves
#print axioms square_moves
#print axioms rim_line
#print axioms rim_cube
#print axioms cut_moves
#print axioms cut₁_moves
#print axioms cut_cont
#print axioms cut₁_cont
#print axioms cut₂_cont
#print axioms cut_far
#print axioms cut_near
#print axioms cut_le
#print axioms bend_moves
#print axioms other_side
#print axioms phase_moves
#print axioms far_moves
#print axioms exp_moves
#print axioms along_self
#print axioms along_other
#print axioms step
#print axioms only
#print axioms phase_side
#print axioms far_side
#print axioms bend_side
#print axioms wave_side
#print axioms wave₁_side
#print axioms wave_moves
#print axioms sum_wave₂
#print axioms rest_is
end Movingwave
