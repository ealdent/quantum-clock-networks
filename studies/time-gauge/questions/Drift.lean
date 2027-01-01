import Curved

/- A universe that goes on for ever, in any choice of slices. The products of the momenta `i` and `j` come with factors `P i j` that depend on the place, as they do when time is measured by a clock carried along. If there is a direction in which a state is carried along evenly, and everything that disturbs it dies out on the way, some state never comes back. -/
namespace Drift
open Kasner MeasureTheory Filter Metric Typical Bare Beats Flight Generate Solved Byparts Founded
open scoped Topology InnerProductSpace ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- How fast a real function changes with the quantity `x i`. -/
noncomputable def rise (i : I) (F : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ := deriv (fun s : ℝ => F (x + s • dir i)) 0

theorem rise_has {F : (I → ℝ) → ℝ} (h : Differentiable ℝ F) (i : I) (x : I → ℝ) : HasDerivAt (fun s : ℝ => F (x + s • dir i)) (fderiv ℝ F x (dir i)) 0 := by
  have a : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • dir i) := by rw [zero_smul, add_zero]; exact (h x).hasFDerivAt
  have l : HasDerivAt (fun s : ℝ => x + s • dir i) (dir i) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dir i)).const_add x
  exact a.comp_hasDerivAt 0 l

theorem rise_at {F : (I → ℝ) → ℝ} (h : Differentiable ℝ F) (i : I) (x : I → ℝ) : rise i F x = fderiv ℝ F x (dir i) := (rise_has h i x).deriv

theorem rises {F : (I → ℝ) → ℝ} (h : Differentiable ℝ F) (i : I) (x : I → ℝ) : HasDerivAt (fun s : ℝ => F (x + s • dir i)) (rise i F x) 0 := by rw [rise_at h]; exact rise_has h i x

theorem rise_smooth {F : (I → ℝ) → ℝ} {m : WithTop ℕ∞} (h : ContDiff ℝ (m + 1) F) (i : I) : ContDiff ℝ m (rise i F) := by
  rw [show rise i F = fun x => fderiv ℝ F x (dir i) from funext (rise_at (h.differentiable (by simp)) i)]
  exact (h.fderiv_right le_rfl).clm_apply contDiff_const

theorem slopes {f : (I → ℝ) → ℂ} (h : Differentiable ℝ f) (i : I) (x : I → ℝ) : HasDerivAt (fun s : ℝ => f (x + s • dir i)) (slope i f x) 0 := by rw [slope_at h]; exact slope_has h i x

/-- The momenta with their factors. -/
noncomputable def push (P : I → I → (I → ℝ) → ℝ) (f : (I → ℝ) → ℂ) (i : I) (x : I → ℝ) : ℂ := ∑ j, (P i j x : ℂ) * slope j f x

/-- **The constraint**: `∑ ∂ᵢ (P i j ∂ⱼ f) + W f`. -/
noncomputable def flux (P : I → I → (I → ℝ) → ℝ) (W : (I → ℝ) → ℝ) (f : (I → ℝ) → ℂ) (x : I → ℝ) : ℂ := ∑ i, slope i (push P f i) x + W x * f x

variable {P : I → I → (I → ℝ) → ℝ} {W S : (I → ℝ) → ℝ}

omit [DecidableEq I] in
theorem coe_smooth {F : (I → ℝ) → ℝ} {m : WithTop ℕ∞} (h : ContDiff ℝ m F) : ContDiff ℝ m fun x => (F x : ℂ) := Complex.ofRealCLM.contDiff.comp h

theorem push_smooth (sP : ∀ i j, ContDiff ℝ 1 (P i j)) {f : (I → ℝ) → ℂ} (h : ContDiff ℝ 2 f) (i : I) : ContDiff ℝ 1 (push P f i) :=
  ContDiff.sum fun j _ => (coe_smooth (sP i j)).mul (slope_smooth (m := 1) h j)

omit [Fintype I] [DecidableEq I] in
theorem sum_out {A : Type*} [Fintype A] {F : A → (I → ℝ) → ℂ} (h : ∀ a, HasCompactSupport (F a)) : HasCompactSupport fun x => ∑ a, F a x := by
  rw [show (fun x => ∑ a, F a x) = ∑ a, F a by ext x; simp]
  exact Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add) HasCompactSupport.zero fun a _ => h a

theorem push_out {f : (I → ℝ) → ℂ} (h : ContDiff ℝ 1 f) (c : HasCompactSupport f) (i : I) : HasCompactSupport (push P f i) := sum_out fun j => (slope_out h c j).mul_left

theorem slope_add {f g : (I → ℝ) → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : I) (x : I → ℝ) : slope i (fun x => f x + g x) x = slope i f x + slope i g x :=
  slope_of ((slopes (hf.differentiable le_rfl) i x).add (slopes (hg.differentiable le_rfl) i x))

theorem slope_smul {f : (I → ℝ) → ℂ} (hf : ContDiff ℝ 1 f) (z : ℂ) (i : I) (x : I → ℝ) : slope i (fun x => z * f x) x = z * slope i f x := slope_of ((slopes (hf.differentiable le_rfl) i x).const_mul z)

/-- The constraint on smooth states, as a map to states. -/
noncomputable def fluxed (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (cW : Continuous W) : smooth I →ₗ[ℂ] State (volume : Measure (I → ℝ)) where
  toFun f := ⟨flux P W f.1, by
    have a : ∀ i, Continuous (slope i (push P f.1 i)) := fun i => (slope_smooth (m := 0) (push_smooth sP f.2 i) i).continuous
    have b := f.1.2.1
    unfold flux
    exact (continuous_finset_sum _ fun i _ => a i).add ((Complex.continuous_ofReal.comp cW).mul b),
    (sum_out fun i => slope_out (push_smooth sP f.2 i) (push_out (ContDiff.of_le (show ContDiff ℝ 2 f.1 from f.2) one_le_two) f.1.2.2 i) i).add f.1.2.2.mul_left⟩
  map_add' f g := ext fun x => by
    have hf : ContDiff ℝ 2 f.1 := f.2
    have hg : ContDiff ℝ 2 g.1 := g.2
    show ∑ i, slope i (push P (fun x => f.1 x + g.1 x) i) x + W x * (f.1 x + g.1 x) = ∑ i, slope i (push P f.1 i) x + W x * f.1 x + (∑ i, slope i (push P g.1 i) x + W x * g.1 x)
    have e : ∀ i, slope i (push P (fun x => f.1 x + g.1 x) i) x = slope i (push P f.1 i) x + slope i (push P g.1 i) x := fun i => by
      rw [show push P (fun x => f.1 x + g.1 x) i = fun y => push P f.1 i y + push P g.1 i y from funext fun y => by
        unfold push; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [slope_add (hf.of_le one_le_two) (hg.of_le one_le_two), mul_add]]
      exact slope_add (push_smooth sP hf i) (push_smooth sP hg i) i x
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib]; ring
  map_smul' z f := ext fun x => by
    have hf : ContDiff ℝ 2 f.1 := f.2
    show ∑ i, slope i (push P (fun x => z * f.1 x) i) x + W x * (z * f.1 x) = z * (∑ i, slope i (push P f.1 i) x + W x * f.1 x)
    have e : ∀ i, slope i (push P (fun x => z * f.1 x) i) x = z * slope i (push P f.1 i) x := fun i => by
      rw [show push P (fun x => z * f.1 x) i = fun y => z * push P f.1 i y from funext fun y => by
        unfold push; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [slope_smul (hf.of_le one_le_two)]; ring]
      exact slope_smul (push_smooth sP hf i) z i x
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum]; ring

theorem fluxed_at (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (cW : Continuous W) (f : smooth I) (x : I → ℝ) : fluxed sP cW f x = flux P W f.1 x := rfl

omit [DecidableEq I] in
theorem sum_state (F : Finset I) (G : I → State (volume : Measure (I → ℝ))) (x : I → ℝ) : (∑ i ∈ F, G i) x = ∑ i ∈ F, G i x := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert a F ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_at, ih]

/-- The constraint is symmetric. -/
theorem fluxed_swap (even : ∀ i j x, P i j x = P j i x) (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (cW : Continuous W) (f g : smooth I) : ⟪fluxed sP cW f, g.1⟫_ℂ = ⟪f.1, fluxed sP cW g⟫_ℂ := by
  have h1 : ∀ f : smooth I, ContDiff ℝ 1 f.1 := fun f => ContDiff.of_le (show ContDiff ℝ 2 f.1 from f.2) one_le_two
  let Z : ∀ {F : (I → ℝ) → ℝ}, Continuous F → State (volume : Measure (I → ℝ)) → State (volume : Measure (I → ℝ)) := fun {F} c f => mul (g := fun x => (F x : ℂ)) (Complex.continuous_ofReal.comp c) f
  let R : I → smooth I → State (volume : Measure (I → ℝ)) := fun i f => ⟨push P f.1 i, (push_smooth sP f.2 i).continuous, push_out (h1 f) f.1.2.2 i⟩
  have sR : ∀ i f, ContDiff ℝ 1 (R i f) := fun i f => push_smooth sP f.2 i
  have real : ∀ {F : (I → ℝ) → ℝ} (c : Continuous F) (f g : State (volume : Measure (I → ℝ))), ⟪Z c f, g⟫_ℂ = ⟪f, Z c g⟫_ℂ := fun {F} c f g => by
    rw [inner_eq, inner_eq]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show conj ((F x : ℂ) * f x) * g x = conj (f x) * (F x * g x)
    rw [map_mul, Complex.conj_ofReal]; ring
  have e : ∀ f, fluxed sP cW f = ∑ i, sl i (R i f) (sR i f) + Z cW f.1 := fun f => ext fun x => by rw [add_at, sum_state]; rfl
  have r : ∀ i f, R i f = ∑ j, Z (sP i j).continuous (sl j f.1 (h1 f)) := fun i f => ext fun x => by rw [sum_state]; rfl
  -- Both sides are the sum of the products of all slopes.
  have a : ∑ i, ⟪sl i (R i f) (sR i f), g.1⟫_ℂ = -∑ i, ∑ j, ⟪sl j f.1 (h1 f), Z (sP i j).continuous (sl i g.1 (h1 g))⟫_ℂ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [slope_swap i (R i f) g.1 (sR i f) (h1 g), r, sum_inner]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => real (sP i j).continuous _ _)
  have b : ∑ i, ⟪f.1, sl i (R i g) (sR i g)⟫_ℂ = -∑ i, ∑ j, ⟪sl i f.1 (h1 f), Z (sP i j).continuous (sl j g.1 (h1 g))⟫_ℂ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have q := slope_swap i f.1 (R i g) (h1 f) (sR i g)
    rw [← neg_eq_iff_eq_neg.mpr q, r, inner_sum]
  rw [e, e, inner_add_left, inner_add_right, sum_inner, inner_sum, real cW, a, b, Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ (ext fun x => ?_)
  show (P j i x : ℂ) * _ = P i j x * _
  rw [even]

theorem flux_mirror (f : (I → ℝ) → ℂ) (x : I → ℝ) : flux P W (fun x => conj (f x)) x = conj (flux P W f x) := by
  unfold flux
  rw [map_add, map_sum, map_mul, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← slope_mirror, show push P (fun x => conj (f x)) i = fun y => conj (push P f i y) from funext fun y => by
    unfold push; rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [slope_mirror, map_mul, Complex.conj_ofReal]]

/-- The real function `F` dies out in the direction `d`, on the way from every bounded region. -/
def Dies (F : (I → ℝ) → ℝ) (d : I → ℝ) : Prop := ∀ r : ℝ, ∃ T K : ℝ, 0 ≤ K ∧ ∀ t, T ≤ t → ∀ y, ‖y‖ ≤ r → |F (y + t • d)| ≤ K / t ^ 2

omit [DecidableEq I] in
theorem Dies.add {F G : (I → ℝ) → ℝ} {d : I → ℝ} (h : Dies F d) (h' : Dies G d) : Dies (fun x => F x + G x) d := fun r => by
  obtain ⟨T, K, K0, b⟩ := h r
  obtain ⟨T', K', K0', b'⟩ := h' r
  refine ⟨max T T', K + K', by positivity, fun t ht y hy => (abs_add_le _ _).trans ?_⟩
  rw [add_div]
  exact add_le_add (b t ((le_max_left _ _).trans ht) y hy) (b' t ((le_max_right _ _).trans ht) y hy)

omit [DecidableEq I] in
theorem Dies.abs {F : (I → ℝ) → ℝ} {d : I → ℝ} (h : Dies F d) : Dies (fun x => |F x|) d := fun r => by
  obtain ⟨T, K, K0, b⟩ := h r
  exact ⟨T, K, K0, fun t ht y hy => by rw [abs_abs]; exact b t ht y hy⟩

omit [DecidableEq I] in
theorem Dies.sum {A : Type*} (s : Finset A) {F : A → (I → ℝ) → ℝ} {d : I → ℝ} (h : ∀ a, Dies (F a) d) : Dies (fun x => ∑ a ∈ s, F a x) d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun r => ⟨0, 0, le_rfl, fun t _ y _ => by simp⟩
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

/-- The velocity that a wave with phase `S` gives to a state, up to a factor `-2`. -/
noncomputable def drive (P : I → I → (I → ℝ) → ℝ) (S : (I → ℝ) → ℝ) (i : I) (x : I → ℝ) : ℝ := ∑ j, P i j x * rise j S x

/-- **What dies out on the way.** `S` is the phase of a wave. The factors `P i j` die out with their slopes, the wave is carried along with the constant velocity `d` up to something that dies out, and the constraint holds for it up to something that dies out. -/
structure Carries (P : I → I → (I → ℝ) → ℝ) (W S : (I → ℝ) → ℝ) (d : I → ℝ) : Prop where
  factor : ∀ i j, Dies (P i j) d
  factor' : ∀ i j, Dies (rise i (P i j)) d
  even : ∀ i, Dies (fun x => 2 * drive P S i x + d i) d
  even' : ∀ i, Dies (rise i (drive P S i)) d
  rest : Dies (fun x => W x - ∑ i, rise i S x * drive P S i x) d

/-- The state `g`, carried along. -/
noncomputable def ride (S : (I → ℝ) → ℝ) (d : I → ℝ) (g : (I → ℝ) → ℂ) (t : ℝ) (x : I → ℝ) : ℂ := g (x - t • d) * phase (-S x)

/-- How fast it changes. -/
noncomputable def pace (S : (I → ℝ) → ℝ) (d : I → ℝ) (g : (I → ℝ) → ℂ) (t : ℝ) (x : I → ℝ) : ℂ := -(∑ i, d i * slope i g (x - t • d)) * phase (-S x)

/-- What is left of the constraint. -/
noncomputable def left (P : I → I → (I → ℝ) → ℝ) (W S : (I → ℝ) → ℝ) (d : I → ℝ) (g : (I → ℝ) → ℂ) (t : ℝ) (x : I → ℝ) : ℂ :=
  (∑ i, (∑ j, Complex.I * (rise i (P i j) x * slope j g (x - t • d) + P i j x * slope i (slope j g) (x - t • d)) - (2 * drive P S i x + d i : ℝ) * slope i g (x - t • d) - rise i (drive P S i) x * g (x - t • d))
    + Complex.I * (W x - ∑ i, rise i S x * drive P S i x : ℝ) * g (x - t • d)) * phase (-S x)

omit [Fintype I] in
theorem along {g : (I → ℝ) → ℂ} {z : ℂ} {i : I} {x y : I → ℝ} (h : HasDerivAt (fun s : ℝ => g (x - y + s • dir i)) z 0) : HasDerivAt (fun s : ℝ => g (x + s • dir i - y)) z 0 :=
  h.congr_of_eventuallyEq (Eventually.of_forall fun s => by show g _ = g _; congr 1; abel)

theorem phase_slope (sS : ContDiff ℝ 2 S) (i : I) (x : I → ℝ) : HasDerivAt (fun s : ℝ => phase (-S (x + s • dir i))) (phase (-S x) * (-Complex.I * ((-rise i S x : ℝ) : ℂ))) 0 := by
  have b : HasDerivAt (fun s : ℝ => phase (-S (x + s • dir i))) (phase (-S (x + (0 : ℝ) • dir i)) * (-Complex.I * ((-rise i S x : ℝ) : ℂ))) 0 := phase_line (g := fun s : ℝ => -S (x + s • dir i)) ((rises (sS.differentiable one_le_two) i x).fun_neg)
  rwa [zero_smul, add_zero] at b

theorem ride_slope (sS : ContDiff ℝ 2 S) (d : I → ℝ) {g : (I → ℝ) → ℂ} (h : ContDiff ℝ 1 g) (t : ℝ) (i : I) (x : I → ℝ) :
    HasDerivAt (fun s : ℝ => ride S d g t (x + s • dir i)) ((slope i g (x - t • d) + Complex.I * rise i S x * g (x - t • d)) * phase (-S x)) 0 := by
  have a := along (slopes (h.differentiable le_rfl) i (x - t • d))
  refine (a.fun_mul (phase_slope sS i x)).congr_deriv ?_
  simp only [zero_smul, add_zero]; push_cast; ring

theorem drive_smooth (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (sS : ContDiff ℝ 2 S) (i : I) : ContDiff ℝ 1 (drive P S i) := ContDiff.sum fun j _ => (sP i j).mul (rise_smooth (m := 1) sS j)

/-- **The constraint on a state that is carried along** is its change, up to what is left. -/
theorem ride_flux (even : ∀ i j x, P i j x = P j i x) (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (sS : ContDiff ℝ 2 S) (d : I → ℝ) {g : (I → ℝ) → ℂ} (h : ContDiff ℝ 2 g) (t : ℝ) (x : I → ℝ) :
    pace S d g t x + Complex.I * flux P W (ride S d g t) x = left P W S d g t x := by
  have h1 : ContDiff ℝ 1 g := h.of_le one_le_two
  have e : ∀ i, push P (ride S d g t) i = fun y => (∑ j, (P i j y : ℂ) * slope j g (y - t • d) + Complex.I * drive P S i y * g (y - t • d)) * phase (-S y) := fun i => funext fun y => by
    unfold push drive
    rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [slope_of (ride_slope sS d h1 t j y)]; push_cast; ring
  have two : ∀ i, slope i (push P (ride S d g t) i) x = (∑ j, (rise i (P i j) x * slope j g (x - t • d) + P i j x * slope i (slope j g) (x - t • d)) + Complex.I * rise i (drive P S i) x * g (x - t • d) + Complex.I * drive P S i x * slope i g (x - t • d)
      + Complex.I * rise i S x * ∑ j, P i j x * slope j g (x - t • d) - rise i S x * drive P S i x * g (x - t • d)) * phase (-S x) := fun i => by
    rw [e]
    have p := fun j => (rises ((sP i j).differentiable le_rfl) i x).ofReal_comp
    have q := (rises ((drive_smooth sP sS i).differentiable le_rfl) i x).ofReal_comp
    have a := along (slopes (h1.differentiable le_rfl) i (x - t • d))
    have a' := fun j => along (slopes ((slope_smooth (m := 1) h j).differentiable le_rfl) i (x - t • d))
    have s := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (p j).fun_mul (a' j)
    refine slope_of (((s.fun_add ((q.const_mul Complex.I).fun_mul a)).fun_mul (phase_slope sS i x)).congr_deriv ?_)
    simp only [zero_smul, add_zero]
    push_cast
    linear_combination ((drive P S i x : ℂ) * rise i S x * g (x - t • d) * phase (-S x)) * Complex.I_sq
  -- The factors are the same for `i` and `j` as for `j` and `i`.
  have swap : ∑ i, (rise i S x : ℂ) * ∑ j, P i j x * slope j g (x - t • d) = ∑ i, (drive P S i x : ℂ) * slope i g (x - t • d) := by
    unfold drive
    simp only [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [even j i]; push_cast; ring
  have key : ∀ i, Complex.I * (∑ j, (rise i (P i j) x * slope j g (x - t • d) + P i j x * slope i (slope j g) (x - t • d)) + Complex.I * rise i (drive P S i) x * g (x - t • d) + Complex.I * drive P S i x * slope i g (x - t • d)
      + Complex.I * rise i S x * ∑ j, P i j x * slope j g (x - t • d) - rise i S x * drive P S i x * g (x - t • d))
      = (∑ j, Complex.I * (rise i (P i j) x * slope j g (x - t • d) + P i j x * slope i (slope j g) (x - t • d)) - (2 * drive P S i x + d i : ℝ) * slope i g (x - t • d) - rise i (drive P S i) x * g (x - t • d)) + d i * slope i g (x - t • d)
        - Complex.I * g (x - t • d) * (rise i S x * drive P S i x : ℝ) - (rise i S x * (∑ j, P i j x * slope j g (x - t • d)) - drive P S i x * slope i g (x - t • d)) := fun i => by
    rw [← Finset.mul_sum]
    push_cast
    linear_combination ((drive P S i x : ℂ) * slope i g (x - t • d) + rise i (drive P S i) x * g (x - t • d) + rise i S x * ∑ j, P i j x * slope j g (x - t • d)) * Complex.I_sq
  unfold flux
  rw [Finset.sum_congr rfl fun i _ => two i, ← Finset.sum_mul, mul_add, ← mul_assoc, Finset.mul_sum, Finset.sum_congr rfl fun i _ => key i, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib (f := fun i => (rise i S x : ℂ) * ∑ j, P i j x * slope j g (x - t • d)), swap, sub_self, sub_zero]
  unfold pace left ride
  rw [Complex.ofReal_sub, Complex.ofReal_sum]
  ring

/-- A state moved by `y`. -/
def put (y : I → ℝ) (f : State (volume : Measure (I → ℝ))) : State (volume : Measure (I → ℝ)) := ⟨fun x => f (x - y), f.2.1.comp (by fun_prop), f.2.2.comp_homeomorph (Homeomorph.subRight y)⟩

omit [DecidableEq I] in
theorem put_norm (y : I → ℝ) (f : State (volume : Measure (I → ℝ))) : ‖put y f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Kasner.sq, Kasner.sq]
  exact integral_sub_right_eq_self (μ := (volume : Measure (I → ℝ))) (fun x => ‖f x‖ ^ 2) y

/-- The state `g`, carried along, as a state. -/
noncomputable def carry (cS : Continuous S) (d : I → ℝ) (g : State (volume : Measure (I → ℝ))) (t : ℝ) : State (volume : Measure (I → ℝ)) :=
  ⟨ride S d g t, (put (t • d) g).2.1.mul (phase_cont.comp cS.neg), (put (t • d) g).2.2.mul_right⟩

omit [DecidableEq I] in
theorem carry_norm (cS : Continuous S) (d : I → ℝ) (g : State (volume : Measure (I → ℝ))) (t : ℝ) : ‖carry cS d g t‖ = ‖g‖ := by
  rw [← put_norm (t • d) g]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Kasner.sq, Kasner.sq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show ‖g (x - t • d) * phase (-S x)‖ ^ 2 = ‖g (x - t • d)‖ ^ 2
  rw [norm_mul, phase_norm, mul_one]

omit [DecidableEq I] in
theorem carry_smooth (sS : ContDiff ℝ 2 S) (d : I → ℝ) {g : State (volume : Measure (I → ℝ))} (h : ContDiff ℝ 2 g) (t : ℝ) : ContDiff ℝ 2 (carry sS.continuous d g t) :=
  (h.comp (contDiff_id.sub contDiff_const)).mul (phase_smooth.comp sS.neg)

omit [DecidableEq I] in
/-- A state is zero beyond some distance, with everything made from it at the same place. -/
theorem far (g : State (volume : Measure (I → ℝ))) : ∃ r, 0 ≤ r ∧ ∀ x, r < ‖x‖ → x ∉ tsupport g := by
  obtain ⟨r, hr⟩ := g.2.2.isBounded.subset_closedBall 0
  refine ⟨max r 0, le_max_right _ _, fun x hx q => ?_⟩
  have := hr q
  rw [mem_closedBall, dist_zero_right] at this; linarith [le_max_left r 0]

theorem slope_zero {g : (I → ℝ) → ℂ} (h : ContDiff ℝ 1 g) {i : I} {x : I → ℝ} (hx : x ∉ tsupport g) : x ∉ tsupport (slope i g) := fun q => hx (by
  rw [show slope i g = fun x => fderiv ℝ g x (dir i) from funext (slope_at (h.differentiable le_rfl) i)] at q
  have : tsupport (fun x => fderiv ℝ g x (dir i)) ⊆ tsupport (fderiv ℝ g) := closure_mono fun y hy => fun e => hy (by show fderiv ℝ g y (dir i) = 0; rw [e]; rfl)
  exact tsupport_fderiv_subset ℝ (this q))

/-- **What is left dies out.** -/
theorem fades {d : I → ℝ} (ca : Carries P W S d) {g : State (volume : Measure (I → ℝ))} (h : ContDiff ℝ 2 g) : ∃ T B : ℝ, 0 < T ∧ 0 ≤ B ∧ ∀ t, T ≤ t → ∀ e : State (volume : Measure (I → ℝ)), (∀ x, e x = left P W S d g t x) → ‖e‖ ≤ B / t ^ 2 := by
  have h1 : ContDiff ℝ 1 g := h.of_le one_le_two
  obtain ⟨r, r0, hr⟩ := far g
  obtain ⟨G₀, b₀⟩ := g.2.1.bounded_above_of_compact_support g.2.2
  have b₁ := fun i => (slope_smooth (m := 1) h i).continuous.bounded_above_of_compact_support (slope_out h1 g.2.2 i)
  have b₂ := fun i => fun j => (slope_smooth (m := 0) (slope_smooth (m := 1) h j) i).continuous.bounded_above_of_compact_support (slope_out (slope_smooth (m := 1) h j) (slope_out h1 g.2.2 j) i)
  choose G₁ b₁ using b₁
  choose G₂ b₂ using b₂
  let G := |G₀| + ∑ i, |G₁ i| + ∑ i, ∑ j, |G₂ i j|
  have s₁ : 0 ≤ ∑ i, |G₁ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have s₂ : 0 ≤ ∑ i, ∑ j, |G₂ i j| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have G0 : 0 ≤ G := by positivity
  have c₀ : ∀ x, ‖g x‖ ≤ G := fun x => (b₀ x).trans ((le_abs_self _).trans (by show |G₀| ≤ |G₀| + _ + _; linarith))
  have c₁ : ∀ i x, ‖slope i g x‖ ≤ G := fun i x => (b₁ i x).trans ((le_abs_self _).trans (by
    have := Finset.single_le_sum (f := fun i => |G₁ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    show |G₁ i| ≤ |G₀| + _ + _; linarith [abs_nonneg G₀]))
  have c₂ : ∀ i j x, ‖slope i (slope j g) x‖ ≤ G := fun i j x => (b₂ i j x).trans ((le_abs_self _).trans (by
    have a := Finset.single_le_sum (f := fun j => |G₂ i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have := Finset.single_le_sum (f := fun i => ∑ j, |G₂ i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    show |G₂ i j| ≤ |G₀| + _ + _; simp only at a this; linarith [abs_nonneg G₀]))
  let M : (I → ℝ) → ℝ := fun x => (∑ i, (∑ j, (|rise i (P i j) x| + |P i j x|) + |2 * drive P S i x + d i| + |rise i (drive P S i) x|)) + |W x - ∑ i, rise i S x * drive P S i x|
  have mM : Dies M d := (Dies.sum _ fun i => ((Dies.sum _ fun j => (ca.factor' i j).abs.add (ca.factor i j).abs).add (ca.even i).abs).add (ca.even' i).abs).add ca.rest.abs
  have M0 : ∀ x, 0 ≤ M x := fun x => add_nonneg (Finset.sum_nonneg fun i _ => add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ => by positivity) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)
  obtain ⟨T, K, K0, bM⟩ := mM r
  let N := ‖Tracks.flat (volume : Measure (I → ℝ)) r‖
  refine ⟨max T 1, K * G * N, by positivity, by positivity, fun t ht e he => ?_⟩
  have t1 : 0 < t := by linarith [(le_max_right T 1).trans ht]
  have big : ∀ x, ‖left P W S d g t x‖ ≤ M x * G := fun x => by
    unfold left
    rw [norm_mul, phase_norm, mul_one]
    refine (norm_add_le _ _).trans ?_
    show _ ≤ ((∑ i, _) + |_|) * G
    rw [add_mul, Finset.sum_mul]
    refine add_le_add (norm_sum_le_of_le _ fun i _ => ?_) ?_
    · have n₁ : ‖∑ j, Complex.I * (rise i (P i j) x * slope j g (x - t • d) + P i j x * slope i (slope j g) (x - t • d))‖ ≤ (∑ j, (|rise i (P i j) x| + |P i j x|)) * G := by
        rw [Finset.sum_mul]
        refine norm_sum_le_of_le _ fun j _ => ?_
        rw [norm_mul, Complex.norm_I, one_mul, add_mul]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (c₁ j _) (abs_nonneg _)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (c₂ i j _) (abs_nonneg _)
      have n₃ : ‖((2 * drive P S i x + d i : ℝ) : ℂ) * slope i g (x - t • d)‖ ≤ |2 * drive P S i x + d i| * G := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (c₁ i _) (abs_nonneg _)
      have n₄ : ‖(rise i (drive P S i) x : ℂ) * g (x - t • d)‖ ≤ |rise i (drive P S i) x| * G := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (c₀ _) (abs_nonneg _)
      refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add n₁ n₃)) n₄).trans (le_of_eq ?_))
      ring
    · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (c₀ _) (abs_nonneg _)
  rw [← put_norm (-(t • d)) e]
  refine (Tracks.small (c := K / t ^ 2 * G) (R := r) (by positivity) (fun y => ?_) fun y hy => ?_).trans (le_of_eq (by show K / t ^ 2 * G * N = _; ring))
  · show ‖e (y - -(t • d))‖ ≤ _
    rw [he, sub_neg_eq_add]
    rcases le_or_gt ‖y‖ r with q | q
    · refine (big _).trans (mul_le_mul_of_nonneg_right ?_ G0)
      have := bM t ((le_max_left _ _).trans ht) y q
      rwa [abs_of_nonneg (M0 _)] at this
    · have z := hr y q
      have z₀ : g y = 0 := image_eq_zero_of_notMem_tsupport z
      have z₁ : ∀ i, slope i g y = 0 := fun i => image_eq_zero_of_notMem_tsupport (slope_zero h1 z)
      have z₂ : ∀ i j, slope i (slope j g) y = 0 := fun i j => image_eq_zero_of_notMem_tsupport (slope_zero (slope_smooth (m := 1) h j) (slope_zero h1 z))
      have : left P W S d g t (y + t • d) = 0 := by unfold left; simp only [add_sub_cancel_right, z₀, z₁, z₂]; simp
      rw [this, norm_zero]; positivity
  · show e (y - -(t • d)) = 0
    have z := hr y hy
    have z₀ : g y = 0 := image_eq_zero_of_notMem_tsupport z
    have z₁ : ∀ i, slope i g y = 0 := fun i => image_eq_zero_of_notMem_tsupport (slope_zero h1 z)
    have z₂ : ∀ i j, slope i (slope j g) y = 0 := fun i j => image_eq_zero_of_notMem_tsupport (slope_zero (slope_smooth (m := 1) h j) (slope_zero h1 z))
    rw [he, sub_neg_eq_add]; unfold left; simp only [add_sub_cancel_right, z₀, z₁, z₂]; simp

theorem pace_has (d : I → ℝ) {g : (I → ℝ) → ℂ} (h : ContDiff ℝ 1 g) (t : ℝ) (x : I → ℝ) : HasDerivAt (fun t => ride S d g t x) (pace S d g t x) t := by
  have a := ((h.differentiable le_rfl) (x - t • d)).hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id t).smul_const d).const_sub x)
  refine (a.mul_const (phase (-S x))).congr_deriv ?_
  unfold pace
  congr 1
  have e : d = ∑ i, d i • dir i := by conv_lhs => rw [pi_eq_sum_univ' d]
                                      rfl
  rw [one_smul, map_neg]
  conv_lhs => rw [show fderiv ℝ g (x - t • d) d = fderiv ℝ g (x - t • d) (∑ i, d i • dir i) from congrArg _ e]
  rw [map_sum]
  simp only [map_smul, slope_at (h.differentiable le_rfl), Complex.real_smul]

/-- The path of the state that is carried along. -/
theorem carry_path (sS : ContDiff ℝ 2 S) (d : I → ℝ) {g : State (volume : Measure (I → ℝ))} (h : ContDiff ℝ 1 g) {v : State (volume : Measure (I → ℝ))} (t : ℝ) (hv : ∀ x, v x = pace S d g t x) : HasDerivAt (carry sS.continuous d g) v t := by
  obtain ⟨r, r0, hr⟩ := far g
  have cs : ∀ i, Continuous (slope i g) := fun i => (slope_smooth (m := 0) h i).continuous
  have cS := sS.continuous
  have cp := phase_cont
  refine Tracks.path (μ := (volume : Measure (I → ℝ))) (F := ride S d g) (F' := pace S d g) (a := t - 1) (R := r + (|t| + 1) * ‖d‖) (r := 1) (by linarith) (fun _ _ _ => rfl) hv (fun s _ x => pace_has d h s x) (by unfold pace; fun_prop) one_pos fun s hs x hx => ?_
  have : g (x - s • d) = 0 := image_eq_zero_of_notMem_tsupport (hr _ (by
    have a := norm_sub_norm_le x (s • d)
    rw [norm_smul, Real.norm_eq_abs] at a
    have b : |s| ≤ |t| + 1 := by have := abs_sub_abs_le_abs_sub s t; linarith
    nlinarith [norm_nonneg d]))
  unfold ride; rw [this, zero_mul]

/-- How fast the state that is carried along changes, as a state. -/
noncomputable def paced (cS : Continuous S) (d : I → ℝ) (g : State (volume : Measure (I → ℝ))) (h : ContDiff ℝ 1 g) (t : ℝ) : State (volume : Measure (I → ℝ)) := ∑ i, (-(d i : ℂ)) • carry cS d (sl i g h) t

theorem paced_at (cS : Continuous S) (d : I → ℝ) (g : State (volume : Measure (I → ℝ))) (h : ContDiff ℝ 1 g) (t : ℝ) (x : I → ℝ) : paced cS d g h t x = pace S d g t x := by
  unfold paced pace
  rw [sum_state, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show -(d i : ℂ) * (slope i g (x - t • d) * phase (-S x)) = _
  ring

theorem paced_norm (cS : Continuous S) (d : I → ℝ) (g : State (volume : Measure (I → ℝ))) (h : ContDiff ℝ 1 g) (t : ℝ) : ‖paced cS d g h t‖ ≤ ∑ i, |d i| * ‖sl i g h‖ :=
  norm_sum_le_of_le _ fun i _ => by rw [norm_smul, carry_norm, norm_neg, Complex.norm_real, Real.norm_eq_abs]

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J}

/-- **Some state never comes back**, whatever the energy operator. -/
theorem away (even : ∀ i j x, P i j x = P j i x) (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (cW : Continuous W) (sS : ContDiff ℝ 2 S) {d : I → ℝ} (d0 : d ≠ 0) (ca : Carries P W S d) {V : ℝ → J →ₗᵢ[ℂ] J} (e : Energy j (flux P W) V) {ψ : Dom V →ₗ[ℂ] ℂ} (still : ∀ t x, ψ (move V e.add t x) = ψ x) : ∃ x : Dom V, Away V (ins V) x := by
  obtain ⟨g, gs, g0, -⟩ := Origin.bump (0 : I → ℝ) one_pos
  have g1 : ContDiff ℝ 1 g := gs.of_le one_le_two
  have N0 : 0 < ‖g‖ := norm_pos_iff.mpr g0
  obtain ⟨T, B, T0, B0, fa⟩ := fades ca gs
  obtain ⟨r, r0, hr⟩ := far g
  let t₀ := max T (2 * B / ‖g‖)
  have t1 : 0 < t₀ := T0.trans_le (le_max_left _ _)
  have tB : B / t₀ ≤ ‖g‖ / 2 := by
    rw [div_le_iff₀ t1]
    have := le_max_right T (2 * B / ‖g‖)
    rw [div_le_iff₀ N0] at this
    show B ≤ ‖g‖ / 2 * t₀
    linarith
  have ch : ∀ t, ∃ x : Dom V, ins V x = j (carry sS.continuous d g t) ∧ gen V x = j (fluxed sP cW ⟨carry sS.continuous d g t, carry_smooth sS d gs t⟩) := fun t => e.gen (carry_smooth sS d gs t) fun x => rfl
  choose u hu Hu using ch
  let v : ℝ → State (volume : Measure (I → ℝ)) := fun t => paced sS.continuous d g g1 t
  have D0 : 0 < ‖d‖ := norm_pos_iff.mpr d0
  refine ⟨u t₀, Escapes.away (world e.none e.add e.cont still) (u := u) (v := fun t => j (v t)) (t₀ := t₀) (T := t₀ + (2 * r + 1) / ‖d‖) (r := ‖g‖ / 2) (δ := ‖g‖ / 2) (b := fun t => B / t₀ - B / t) (b' := fun t => B / t ^ 2) (fun t _ => ?_) (by simp) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (half_pos N0) fun t ht => ?_⟩
  · rw [show (fun t => ins V (u t)) = fun t => j (carry sS.continuous d g t) from funext hu]
    exact (j.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (carry_path sS d g1 t (paced_at sS.continuous d g g1 t))
  · have tp : 0 < t := t1.trans_le ht
    have := ((hasDerivAt_inv tp.ne').const_mul B).const_sub (B / t₀)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [div_eq_mul_inv])
    field_simp
  · rw [Hu, ← map_smul, ← map_add, j.norm_map]
    refine fa t ((le_max_left _ _).trans ht) _ fun x => ?_
    show paced sS.continuous d g g1 t x + Complex.I * flux P W (ride S d g t) x = _
    rw [paced_at, ride_flux even sP sS d gs]
  · have : 0 ≤ B / t := div_nonneg B0 (t1.trans_le ht).le
    show B / t₀ - B / t ≤ _; linarith
  · rw [← (ins V).norm_map, map_sub, hu, hu, ← map_sub, j.norm_map]
    have o : ⟪carry sS.continuous d g t, carry sS.continuous d g t₀⟫_ℂ = 0 := by
      rw [inner_eq]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      show conj (g (x - t • d) * phase (-S x)) * (g (x - t₀ • d) * phase (-S x)) = 0
      by_cases a : r < ‖x - t • d‖
      · rw [image_eq_zero_of_notMem_tsupport (hr _ a)]; simp
      · rw [image_eq_zero_of_notMem_tsupport (hr (x - t₀ • d) ?_)]; · simp
        have q : ‖(t - t₀) • d‖ ≤ ‖x - t₀ • d‖ + ‖x - t • d‖ := by
          rw [show (t - t₀) • d = (x - t₀ • d) - (x - t • d) by rw [sub_smul]; abel]; exact norm_sub_le _ _
        rw [norm_smul, Real.norm_eq_abs] at q
        have p : (2 * r + 1) / ‖d‖ ≤ t - t₀ := by linarith
        rw [div_le_iff₀ D0] at p
        have := mul_le_mul_of_nonneg_right (le_abs_self (t - t₀)) D0.le
        linarith [not_lt.mp a]
    have q := norm_sub_sq (𝕜 := ℂ) (carry sS.continuous d g t) (carry sS.continuous d g t₀)
    rw [o, carry_norm, carry_norm] at q
    simp only [map_zero, mul_zero, sub_zero] at q
    nlinarith [norm_nonneg (carry sS.continuous d g t - carry sS.continuous d g t₀)]

theorem wide_slope {g : State (volume : Measure (I → ℝ))} (h : ContDiff ℝ 1 g) {L : ℝ} (L0 : 0 < L) (h' : ContDiff ℝ 1 (Curved.wide g L0)) (i : I) : sl i (Curved.wide g L0) h' = ((L⁻¹ : ℝ) : ℂ) • Curved.wide (sl i g h) L0 := ext fun x => by
  have d : HasDerivAt (fun s : ℝ => g (L⁻¹ • x + s • dir i)) (slope i g (L⁻¹ • x)) (L⁻¹ * 0) := by rw [mul_zero]; exact slopes (h.differentiable le_rfl) _ _
  have l : HasDerivAt (fun s : ℝ => L⁻¹ * s) L⁻¹ 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul L⁻¹
  have := (d.scomp (0 : ℝ) l).const_mul (size I L : ℂ)
  rw [Complex.real_smul] at this
  show slope i (fun x => size I L * g (L⁻¹ • x)) x = ((L⁻¹ : ℝ) : ℂ) * (size I L * slope i g (L⁻¹ • x))
  rw [← mul_assoc, mul_comm ((L⁻¹ : ℝ) : ℂ), mul_assoc]
  refine slope_of (this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  show size I L * g _ = size I L * g _
  rw [smul_add, smul_smul]

/-- Some states change as slowly as one likes when they are carried along: the wide ones. -/
theorem slow (d : I → ℝ) {ε : ℝ} (ε0 : 0 < ε) : ∃ w : State (volume : Measure (I → ℝ)), ∃ h : ContDiff ℝ 2 w, 0 < ‖w‖ ∧ ∑ i, |d i| * ‖sl i w (h.of_le one_le_two)‖ ≤ ε * ‖w‖ := by
  obtain ⟨g, gs, g0, -⟩ := Origin.bump (0 : I → ℝ) one_pos
  have g1 : ContDiff ℝ 1 g := gs.of_le one_le_two
  have N0 : 0 < ‖g‖ := norm_pos_iff.mpr g0
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ i, |d i| * ‖sl i g g1‖ := ⟨_, rfl⟩
  have A0 : 0 ≤ A := hA ▸ Finset.sum_nonneg fun i _ => by positivity
  obtain ⟨L, hL⟩ : ∃ L, L = A / (ε * ‖g‖) + 1 := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  have ws : ContDiff ℝ 2 (Curved.wide g L0) := contDiff_const.mul (gs.comp (contDiff_const_smul _))
  refine ⟨Curved.wide g L0, ws, by rwa [Curved.wide_norm], ?_⟩
  have e : ∀ i, |d i| * ‖sl i (Curved.wide g L0) (ws.of_le one_le_two)‖ = L⁻¹ * (|d i| * ‖sl i g g1‖) := fun i => by
    rw [wide_slope g1 L0 _ i, norm_smul, Curved.wide_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr L0)]; ring
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum, ← hA, Curved.wide_norm, inv_mul_le_iff₀ L0]
  have : A / (ε * ‖g‖) * (ε * ‖g‖) = A := div_mul_cancel₀ _ (by positivity)
  rw [hL]; nlinarith [mul_pos ε0 N0]

/-- The constraint on a state that is carried along is at most its change and what is left. -/
theorem cost (even : ∀ i j x, P i j x = P j i x) (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (cW : Continuous W) (sS : ContDiff ℝ 2 S) {d : I → ℝ} {w : State (volume : Measure (I → ℝ))} (ws : ContDiff ℝ 2 w) {t b : ℝ} (fa : ∀ e : State (volume : Measure (I → ℝ)), (∀ x, e x = left P W S d w t x) → ‖e‖ ≤ b) :
    ‖fluxed sP cW ⟨carry sS.continuous d w t, carry_smooth sS d ws t⟩‖ ≤ ∑ i, |d i| * ‖sl i w (ws.of_le one_le_two)‖ + b := by
  have ln := fa (paced sS.continuous d w (ws.of_le one_le_two) t + Complex.I • fluxed sP cW ⟨carry sS.continuous d w t, carry_smooth sS d ws t⟩) fun x => by
    show paced sS.continuous d w _ t x + Complex.I * flux P W (ride S d w t) x = _
    rw [paced_at, ride_flux even sP sS d ws]
  have q := norm_sub_le (paced sS.continuous d w (ws.of_le one_le_two) t + Complex.I • fluxed sP cW ⟨carry sS.continuous d w t, carry_smooth sS d ws t⟩) (paced sS.continuous d w (ws.of_le one_le_two) t)
  rw [add_sub_cancel_left, norm_smul, Complex.norm_I, one_mul] at q
  linarith [paced_norm sS.continuous d w (ws.of_le one_le_two) t]

/-- **The constraint nearly holds** in some states of finite length, as nearly as one likes: wide states that are carried far along. -/
theorem null (even : ∀ i j x, P i j x = P j i x) (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (cW : Continuous W) (sS : ContDiff ℝ 2 S) {d : I → ℝ} (ca : Carries P W S d) {V : ℝ → J →ₗᵢ[ℂ] J} (e : Energy j (flux P W) V) {ε : ℝ} (ε0 : 0 < ε) : ∃ x : Dom V, ‖x‖ = 1 ∧ ‖gen V x‖ ≤ ε := by
  obtain ⟨w, ws, N0, sl⟩ := slow d (half_pos ε0)
  obtain ⟨T, B, T0, B0, fa⟩ := fades ca ws
  obtain ⟨t, tT, t1, tB⟩ : ∃ t, T ≤ t ∧ 1 ≤ t ∧ B / (ε / 2 * ‖w‖) ≤ t := ⟨max (max T 1) (B / (ε / 2 * ‖w‖)), (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  have p0 : 0 < ε / 2 * ‖w‖ := by positivity
  have hB : B / t ^ 2 ≤ ε / 2 * ‖w‖ := by
    rw [div_le_iff₀ p0] at tB
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg p0.le (mul_nonneg (by linarith : 0 ≤ t) (by linarith : 0 ≤ t - 1))]
  have hn := cost even sP cW sS ws (fa t tT)
  obtain ⟨x, hx, Hx⟩ := e.gen (f := carry sS.continuous d w t) (g := fluxed sP cW ⟨carry sS.continuous d w t, carry_smooth sS d ws t⟩) (carry_smooth sS d ws t) fun _ => rfl
  have nx : ‖x‖ = ‖w‖ := by rw [← (ins V).norm_map, hx, j.norm_map, carry_norm]
  refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩
  · rw [norm_smul, nx, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ N0.ne']
  · rw [map_smul, norm_smul, Hx, j.norm_map, Complex.norm_real, norm_inv, norm_norm, inv_mul_le_iff₀ N0, mul_comm ‖w‖]
    linarith

/-- **Time in a universe that goes on for ever.** Let the constraint be `∑ ∂ᵢ (P i j ∂ⱼ) + W`, with any smooth factors. Let there be a wave with phase `S` that is carried along evenly, in a direction in which all that disturbs it dies out.
    There is an energy operator. Whichever one takes, there are states that never change, and in each of them almost every question with two or more "yes" states tells time and law, for ever. -/
theorem emerges [CompleteSpace J] (dense : DenseRange j) (even : ∀ i j x, P i j x = P j i x) (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (cW : Continuous W) (sS : ContDiff ℝ 2 S) {d : I → ℝ} (d0 : d ≠ 0) (ca : Carries P W S d) : Emerges j (flux P W) :=
  Founded.emerges dense (fluxed sP cW) (fluxed_at sP cW) (fluxed_swap even sP cW) flux_mirror (fun V e => by
    obtain ⟨ψ, -, still⟩ := unchanging e.none e.add e.cont fun _ ε0 => null even sP cW sS ca e ε0
    exact away even sP cW sS d0 ca e still) fun _ e _ ε0 => null even sP cW sS ca e ε0

#print axioms fluxed_swap
#print axioms ride_flux
#print axioms away
#print axioms emerges
end Drift
