import Mass

/- The constraint on a state that is carried along with the universe, with its fields at rest. What is left of the constraint is a sum of terms that all die out. -/
namespace Heavy
open Kasner MeasureTheory Filter Metric Flight Founded Drift Hubble Rescale Tame Mass
open scoped Topology ComplexConjugate

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] (a : K → I)

theorem way_add {f g : (I ⊕ K → ℝ) → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : I) (y : I ⊕ K → ℝ) : way a i (fun y => f y + g y) y = way a i f y + way a i g y := by
  have s : ∀ b, slope b (fun y => f y + g y) y = slope b f y + slope b g y := fun b => slope_of ((slopes hf b y).add (slopes hg b y))
  unfold way
  simp only [s]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

omit [Fintype I] in
theorem way_zero (i : I) (y : I ⊕ K → ℝ) : way a i (fun _ => 0) y = 0 := by
  have s : ∀ b, slope b (fun _ : I ⊕ K → ℝ => (0 : ℂ)) y = 0 := fun b => deriv_const _ _
  unfold way; simp only [s]; simp

theorem way_sum {B : Type*} (s : Finset B) {f : B → (I ⊕ K → ℝ) → ℂ} (h : ∀ b, Differentiable ℝ (f b)) (i : I) (y : I ⊕ K → ℝ) : way a i (fun y => ∑ b ∈ s, f b y) y = ∑ b ∈ s, way a i (f b) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact way_zero a i y
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    rw [way_add a (h b) (by fun_prop) i y, ih]

/-- A factor made of the sizes only. -/
theorem way_low {u : (I → ℝ) → ℝ} (hu : Differentiable ℝ u) {f : (I ⊕ K → ℝ) → ℂ} (hf : Differentiable ℝ f) (i : I) (y : I ⊕ K → ℝ) : way a i (fun y => (u (low y) : ℂ) * f y) y = rise i u (low y) * f y + u (low y) * way a i f y := by
  have s₁ : slope (Sum.inl i) (fun y => (u (low y) : ℂ) * f y) y = rise i u (low y) * f y + u (low y) * slope (Sum.inl i) f y := by
    have h : HasDerivAt (fun s : ℝ => u (low (y + s • dir (Sum.inl i)))) (rise i u (low y)) 0 := by simp only [low_step]; exact rises hu i _
    have := h.ofReal_comp.fun_mul (slopes hf (Sum.inl i) y)
    simp only [zero_smul, add_zero] at this
    exact slope_of this
  have s₂ : ∀ k, slope (Sum.inr k) (fun y => (u (low y) : ℂ) * f y) y = u (low y) * slope (Sum.inr k) f y := fun k => by
    have := (slopes hf (Sum.inr k) y).const_mul (u (low y) : ℂ)
    exact slope_of (this.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp only [low_stay]))
  unfold way
  rw [s₁, mul_add, Finset.mul_sum, add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [s₂]; split_ifs <;> ring

variable {S : (I → ℝ) → ℝ}

/-- The phase of the wave. -/
noncomputable def turned (S : (I → ℝ) → ℝ) (y : I ⊕ K → ℝ) : ℂ := phase (-S (low y))

omit [DecidableEq I] [DecidableEq K] in
theorem turned_smooth (sS : ContDiff ℝ 2 S) : ContDiff ℝ 2 (turned (K := K) S) := phase_smooth.comp (sS.comp low_smooth).neg

/-- A state with this phase. -/
theorem way_phase (sS : ContDiff ℝ 2 S) {f : (I ⊕ K → ℝ) → ℂ} (hf : Differentiable ℝ f) (i : I) (y : I ⊕ K → ℝ) : way a i (fun y => f y * turned S y) y = (way a i f y + Complex.I * rise i S (low y) * f y) * turned S y := by
  have s₁ : slope (Sum.inl i) (fun y => f y * turned S y) y = (slope (Sum.inl i) f y + Complex.I * rise i S (low y) * f y) * turned S y := by
    have h : HasDerivAt (fun s : ℝ => turned S (y + s • dir (Sum.inl i))) (phase (-S (low y)) * (-Complex.I * ((-rise i S (low y) : ℝ) : ℂ))) 0 := by unfold turned; simp only [low_step]; exact phase_slope sS i _
    have := (slopes hf (Sum.inl i) y).fun_mul h
    simp only [zero_smul, add_zero] at this
    refine (slope_of this).trans ?_
    unfold turned; push_cast; ring
  have s₂ : ∀ k, slope (Sum.inr k) (fun y => f y * turned S y) y = slope (Sum.inr k) f y * turned S y := fun k => by
    have := (slopes hf (Sum.inr k) y).mul_const (turned S y)
    exact slope_of (this.congr_of_eventuallyEq (Eventually.of_forall fun s => by unfold turned; simp only [low_stay]))
  have t : ∀ k, (if a k = i then (3 / 2 : ℂ) * (y (Sum.inr k) * slope (Sum.inr k) (fun y => f y * turned S y) y + f y * turned S y / 2) else 0) = (if a k = i then (3 / 2 : ℂ) * (y (Sum.inr k) * slope (Sum.inr k) f y + f y / 2) else 0) * turned S y := fun k => by
    rw [s₂]; split_ifs <;> ring
  unfold way
  rw [Finset.sum_congr rfl fun k _ => t k, ← Finset.sum_mul, s₁]; ring

variable {P : I → I → (I → ℝ) → ℝ}

/-- **The constraint on a state with this phase.** -/
theorem law_phase (even : ∀ i j x, P i j x = P j i x) (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (sS : ContDiff ℝ 2 S) (W : (I ⊕ K → ℝ) → ℝ) {f : (I ⊕ K → ℝ) → ℂ} (hf : ContDiff ℝ 2 f) (y : I ⊕ K → ℝ) :
    law a P W (fun y => f y * turned S y) y = (∑ i, ∑ j, (rise i (P i j) (low y) * way a j f y + P i j (low y) * way a i (way a j f) y) + Complex.I * ∑ i, rise i (drive P S i) (low y) * f y + 2 * Complex.I * ∑ i, drive P S i (low y) * way a i f y
      - 1 / 2 * ∑ k, slope (Sum.inr k) (slope (Sum.inr k) f) y + ((W y - ∑ i, rise i S (low y) * drive P S i (low y) : ℝ) : ℂ) * f y) * turned S y := by
  have hf1 : Differentiable ℝ f := hf.differentiable one_le_two
  have hw : ∀ j, Differentiable ℝ (way a j f) := fun j => (way_smooth a (m := 1) hf j).differentiable le_rfl
  have hp : ∀ i j, Differentiable ℝ fun y : I ⊕ K → ℝ => (P i j (low y) : ℂ) := fun i j => (coe_smooth ((sP i j).comp (low_smooth (m := 1)))).differentiable le_rfl
  have hq : ∀ i, Differentiable ℝ fun y : I ⊕ K → ℝ => (drive P S i (low y) : ℂ) := fun i => (coe_smooth ((drive_smooth sP sS i).comp (low_smooth (m := 1)))).differentiable le_rfl
  -- The momenta with their factors.
  have one : ∀ i, (fun y => ∑ j, (P i j (low y) : ℂ) * way a j (fun y => f y * turned S y) y) = fun y => (∑ j, (P i j (low y) : ℂ) * way a j f y + Complex.I * (drive P S i (low y) * f y)) * turned S y := fun i => funext fun y => by
    unfold drive
    rw [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [way_phase a sS hf1]; push_cast; ring
  have two : ∀ i, way a i (fun y => ∑ j, (P i j (low y) : ℂ) * way a j (fun y => f y * turned S y) y) y = (∑ j, (rise i (P i j) (low y) * way a j f y + P i j (low y) * way a i (way a j f) y) + Complex.I * (rise i (drive P S i) (low y) * f y + drive P S i (low y) * way a i f y)
      + Complex.I * rise i S (low y) * (∑ j, (P i j (low y) : ℂ) * way a j f y + Complex.I * (drive P S i (low y) * f y))) * turned S y := fun i => by
    have d₁ : Differentiable ℝ fun y => ∑ j, (P i j (low y) : ℂ) * way a j f y := by
      have := fun j => (hp i j).mul (hw j)
      fun_prop
    have d₂ : Differentiable ℝ fun y => Complex.I * (drive P S i (low y) * f y) := ((hq i).mul hf1).const_mul _
    have d₃ : Differentiable ℝ fun y => ∑ j, (P i j (low y) : ℂ) * way a j f y + Complex.I * (drive P S i (low y) * f y) := d₁.add d₂
    have c : way a i (fun y => Complex.I * (drive P S i (low y) * f y)) y = Complex.I * (rise i (drive P S i) (low y) * f y + drive P S i (low y) * way a i f y) := by
      have e : (fun y : I ⊕ K → ℝ => Complex.I * (drive P S i (low y) * f y)) = fun y => (drive P S i (low y) : ℂ) * (Complex.I * f y) := funext fun y => by ring
      have z : way a i (fun y => Complex.I * f y) y = Complex.I * way a i f y := by
        have s : ∀ b, slope b (fun y => Complex.I * f y) y = Complex.I * slope b f y := fun b => slope_of ((slopes hf1 b y).const_mul _)
        unfold way; simp only [s]; rw [mul_add, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      rw [e, way_low a ((drive_smooth sP sS i).differentiable le_rfl) (hf1.const_mul _), z]; ring
    rw [one, way_phase a sS d₃, way_add a d₁ d₂, c, way_sum a Finset.univ (f := fun j y => (P i j (low y) : ℂ) * way a j f y) fun j => (hp i j).mul (hw j)]
    congr 3
    exact Finset.sum_congr rfl fun j _ => way_low a ((sP i j).differentiable le_rfl) (hw j) i y
  have three : ∀ k, slope (Sum.inr k) (slope (Sum.inr k) fun y => f y * turned S y) y = slope (Sum.inr k) (slope (Sum.inr k) f) y * turned S y := fun k => by
    have m : ∀ {g : (I ⊕ K → ℝ) → ℂ}, Differentiable ℝ g → slope (Sum.inr k) (fun y => g y * turned S y) = fun y => slope (Sum.inr k) g y * turned S y := fun hg => funext fun y =>
      slope_of (((slopes hg (Sum.inr k) y).mul_const (turned S y)).congr_of_eventuallyEq (Eventually.of_forall fun s => by unfold turned; simp only [low_stay]))
    rw [m hf1, m ((slope_smooth (m := 1) hf _).differentiable le_rfl)]
  -- The factors are the same for `i` and `j` as for `j` and `i`.
  have swap : ∑ i, (rise i S (low y) : ℂ) * ∑ j, (P i j (low y) : ℂ) * way a j f y = ∑ i, (drive P S i (low y) : ℂ) * way a i f y := by
    unfold drive
    simp only [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [even j i]; push_cast; ring
  unfold law
  rw [Finset.sum_congr rfl fun i _ => two i, Finset.sum_congr rfl fun k _ => three k, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have x₁ : ∑ i, Complex.I * ((rise i (drive P S i) (low y) : ℂ) * f y + drive P S i (low y) * way a i f y) = Complex.I * ∑ i, rise i (drive P S i) (low y) * f y + Complex.I * ∑ i, drive P S i (low y) * way a i f y := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  have x₂ : ∑ i, Complex.I * (rise i S (low y) : ℂ) * (∑ j, (P i j (low y) : ℂ) * way a j f y + Complex.I * (drive P S i (low y) * f y)) = Complex.I * ∑ i, drive P S i (low y) * way a i f y - (∑ i, (rise i S (low y) : ℂ) * drive P S i (low y)) * f y := by
    rw [← swap, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination ((rise i S (low y) : ℂ) * drive P S i (low y) * f y) * Complex.I_sq
  rw [x₁, x₂]
  push_cast; ring

variable {g : (I → ℝ) → ℂ} {d : I → ℝ} {ζ : K → ℂ}

/-- The state that is carried along, without its phase. -/
noncomputable def ship (g : (I → ℝ) → ℂ) (d : I → ℝ) (ζ : K → ℂ) (t : ℝ) (y : I ⊕ K → ℝ) : ℂ := g (low y - t • d) * (table (t⁻¹ • high y) * bell ζ y)

omit [DecidableEq I] [DecidableEq K] in
theorem shift_smooth {n : WithTop ℕ∞} (h : ContDiff ℝ n g) (d : I → ℝ) (t : ℝ) : ContDiff ℝ n fun y : I ⊕ K → ℝ => g (low y - t • d) := h.comp (low_smooth.sub contDiff_const)

omit [DecidableEq I] [DecidableEq K] in
theorem high_smooth {n : WithTop ℕ∞} : ContDiff ℝ n (high : (I ⊕ K → ℝ) → K → ℝ) := contDiff_pi.mpr fun _ => contDiff_apply ℝ ℝ _

omit [DecidableEq I] [DecidableEq K] in
theorem cut_smooth (t : ℝ) : ContDiff ℝ 2 fun y : I ⊕ K → ℝ => table (t⁻¹ • high y) := table_smooth.comp (high_smooth.const_smul t⁻¹)

omit [DecidableEq I] [DecidableEq K] in
theorem ship_smooth (h : ContDiff ℝ 2 g) (d : I → ℝ) (ζ : K → ℂ) (t : ℝ) : ContDiff ℝ 2 (ship g d ζ t) := (shift_smooth h d t).mul ((cut_smooth t).mul bell_smooth)

theorem cut_slope (t : ℝ) (k : K) (y : I ⊕ K → ℝ) : HasDerivAt (fun s : ℝ => table (t⁻¹ • high (y + s • dir (Sum.inr k)))) (((t⁻¹ : ℝ) : ℂ) * slope k table (t⁻¹ • high y)) 0 := by
  have := slopes ((cut_smooth (I := I) t).differentiable one_le_two) (Sum.inr k) y
  rwa [slope_high k fun z => table (t⁻¹ • z), slope_scale (slopes (table_smooth.differentiable one_le_two) k _)] at this

theorem cut_slope' (t : ℝ) (k : K) (y : I ⊕ K → ℝ) : HasDerivAt (fun s : ℝ => slope k table (t⁻¹ • high (y + s • dir (Sum.inr k)))) (((t⁻¹ : ℝ) : ℂ) * slope k (slope k table) (t⁻¹ • high y)) 0 := by
  have q := (slope_smooth (m := 1) (table_smooth (K := K)) k)
  have h : ContDiff ℝ 1 fun y : I ⊕ K → ℝ => slope k table (t⁻¹ • high y) := q.comp (high_smooth.const_smul t⁻¹)
  have := slopes (h.differentiable le_rfl) (Sum.inr k) y
  rwa [slope_high k fun z => slope k table (t⁻¹ • z), slope_scale (slopes (q.differentiable le_rfl) k _)] at this

theorem ship_low (h : ContDiff ℝ 2 g) (d : I → ℝ) (ζ : K → ℂ) (t : ℝ) (i : I) (y : I ⊕ K → ℝ) : slope (Sum.inl i) (ship g d ζ t) y = slope i g (low y - t • d) * (table (t⁻¹ • high y) * bell ζ y) := by
  have a := slopes ((shift_smooth (K := K) h d t).differentiable one_le_two) (Sum.inl i) y
  rw [slope_low i fun x => g (x - t • d), slope_shift] at a
  have := a.mul_const (table (t⁻¹ • high y) * bell ζ y)
  refine slope_of (this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  show g _ * (table (t⁻¹ • high _) * Complex.exp (-(1 / 2) * ∑ k, ζ k * (high (y + s • dir (Sum.inl i)) k : ℂ) ^ 2)) = _
  rw [high_stay]; rfl

theorem bell_has (ζ : K → ℂ) (k : K) (y : I ⊕ K → ℝ) : HasDerivAt (fun s : ℝ => bell ζ (y + s • dir (Sum.inr k))) (-(ζ k) * y (Sum.inr k) * bell ζ y) 0 := by
  rw [← bell_slope]; exact slopes (bell_smooth.differentiable (n := 1) le_rfl) _ _

theorem ship_high (g : (I → ℝ) → ℂ) (d : I → ℝ) (ζ : K → ℂ) (t : ℝ) (k : K) (y : I ⊕ K → ℝ) :
    slope (Sum.inr k) (ship g d ζ t) y = g (low y - t • d) * ((((t⁻¹ : ℝ) : ℂ) * slope k table (t⁻¹ • high y) - ζ k * y (Sum.inr k) * table (t⁻¹ • high y)) * bell ζ y) := by
  have := ((cut_slope t k y).fun_mul (bell_has ζ k y)).const_mul (g (low y - t • d))
  simp only [zero_smul, add_zero] at this
  refine (slope_of (this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))).trans (by ring)
  show g (low _ - t • d) * _ = _
  rw [low_stay]

theorem ship_high' (g : (I → ℝ) → ℂ) (d : I → ℝ) (ζ : K → ℂ) (t : ℝ) (k : K) (y : I ⊕ K → ℝ) :
    slope (Sum.inr k) (slope (Sum.inr k) (ship g d ζ t)) y = g (low y - t • d) * ((((t⁻¹ : ℝ) : ℂ) * (((t⁻¹ : ℝ) : ℂ) * slope k (slope k table) (t⁻¹ • high y)) - 2 * ζ k * y (Sum.inr k) * (((t⁻¹ : ℝ) : ℂ) * slope k table (t⁻¹ • high y))
      + (ζ k ^ 2 * y (Sum.inr k) ^ 2 - ζ k) * table (t⁻¹ • high y)) * bell ζ y) := by
  rw [show slope (Sum.inr k) (ship g d ζ t) = _ from funext (ship_high g d ζ t k)]
  have c := (coord (Sum.inr k) (Sum.inr k : I ⊕ K) y).ofReal_comp
  rw [dir_at, if_pos rfl] at c
  have := ((((cut_slope' t k y).const_mul ((t⁻¹ : ℝ) : ℂ)).fun_sub ((c.const_mul (ζ k)).fun_mul (cut_slope t k y))).fun_mul (bell_has ζ k y)).const_mul (g (low y - t • d))
  simp only [zero_smul, add_zero] at this
  refine (slope_of (this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))).trans (by push_cast; ring)
  show g (low _ - t • d) * _ = _
  rw [low_stay]

/-- How fast the state changes at a place. The first part comes from the sizes, the second from the cut. -/
noncomputable def goes (g : (I → ℝ) → ℂ) (d : I → ℝ) (ζ : K → ℂ) (t : ℝ) (y : I ⊕ K → ℝ) : ℂ := -(∑ i, d i * slope i g (low y - t • d)) * (table (t⁻¹ • high y) * bell ζ y)

noncomputable def widens (g : (I → ℝ) → ℂ) (d : I → ℝ) (ζ : K → ℂ) (t : ℝ) (y : I ⊕ K → ℝ) : ℂ := g (low y - t • d) * ∑ k, -(((t⁻¹ : ℝ) : ℂ) * (((t⁻¹ : ℝ) : ℂ) * (y (Sum.inr k) * (slope k table (t⁻¹ • high y) * bell ζ y))))

theorem ship_has (h : ContDiff ℝ 2 g) (d : I → ℝ) (ζ : K → ℂ) {t : ℝ} (t0 : t ≠ 0) (y : I ⊕ K → ℝ) : HasDerivAt (fun t => ship g d ζ t y) (goes g d ζ t y + widens g d ζ t y) t := by
  have h1 := h.differentiable one_le_two
  have a : HasDerivAt (fun t => g (low y - t • d)) (-(∑ i, d i * slope i g (low y - t • d))) t := by
    have := (h1 (low y - t • d)).hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id t).smul_const d).const_sub (low y))
    refine this.congr_deriv ?_
    rw [one_smul, map_neg]
    rw [show fderiv ℝ g (low y - t • d) d = fderiv ℝ g (low y - t • d) (∑ i, d i • dir i) from congrArg _ (pi_eq_sum_univ' d), map_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, slope_at h1, Complex.real_smul]
  have b : HasDerivAt (fun t : ℝ => table (t⁻¹ • high y)) (∑ k, -(((t⁻¹ : ℝ) : ℂ) * (((t⁻¹ : ℝ) : ℂ) * (y (Sum.inr k) * slope k table (t⁻¹ • high y))))) t := by
    have h2 := (table_smooth (K := K)).differentiable one_le_two
    have := (h2 (t⁻¹ • high y)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_inv t0).smul_const (high y))
    refine this.congr_deriv ?_
    conv_lhs => enter [2, 2]; rw [show high y = ∑ k, high y k • dir k from pi_eq_sum_univ' (high y)]
    rw [map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, slope_at h2, Complex.real_smul, Complex.real_smul]
    unfold high; push_cast; field_simp
  have := a.fun_mul (b.mul_const (bell ζ y))
  refine this.congr_deriv ?_
  unfold goes widens
  rw [Finset.sum_mul]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by ring

#print axioms law_phase
#print axioms ship_high'
end Heavy
