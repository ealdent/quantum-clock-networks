import Coupled

/- A flat universe without a cosmological constant, in the time of clocks that are carried along. It expands for ever, but slower and slower: its size goes as the time to the power 2/3. There is matter at rest, light, and any number of fields without mass. -/
namespace Slowing
open Kasner MeasureTheory Filter Metric Flight Generate Byparts Founded Solved Bare Beats Drift Hubble Stretched Sectors
open scoped InnerProductSpace ComplexConjugate Topology

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- All that keeps a state that is carried along from obeying the constraint. -/
noncomputable def stir (P : I → I → (I → ℝ) → ℝ) (W S : (I → ℝ) → ℝ) (d : I → ℝ) (x : I → ℝ) : ℝ :=
  (∑ i, (∑ j, (|rise i (P i j) x| + |P i j x|) + |2 * drive P S i x + d i| + |rise i (drive P S i) x|)) + |W x - ∑ i, rise i S x * drive P S i x|

/-- **What is left at one time** is at most as large as what stirs the state at this time. -/
theorem left_le {g : State (volume : Measure (I → ℝ))} (h : ContDiff ℝ 2 g) {r : ℝ} (hr : ∀ x, r < ‖x‖ → x ∉ tsupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : I → I → (I → ℝ) → ℝ) (W S : (I → ℝ) → ℝ) (d : I → ℝ) (t m : ℝ), 0 ≤ m → (∀ y, ‖y‖ ≤ r → stir P W S d (y + t • d) ≤ m) →
      ∀ e : State (volume : Measure (I → ℝ)), (∀ x, e x = left P W S d g t x) → ‖e‖ ≤ C * m := by
  have h1 : ContDiff ℝ 1 g := h.of_le one_le_two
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
  let N := ‖Tracks.flat (volume : Measure (I → ℝ)) r‖
  refine ⟨G * N, by positivity, fun P W S d t m m0 hm e he => ?_⟩
  have big : ∀ x, ‖left P W S d g t x‖ ≤ stir P W S d x * G := fun x => by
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
  have gone : ∀ y, r < ‖y‖ → left P W S d g t (y + t • d) = 0 := fun y q => by
    have z := hr y q
    have z₀ : g y = 0 := image_eq_zero_of_notMem_tsupport z
    have z₁ : ∀ i, slope i g y = 0 := fun i => image_eq_zero_of_notMem_tsupport (slope_zero h1 z)
    have z₂ : ∀ i j, slope i (slope j g) y = 0 := fun i j => image_eq_zero_of_notMem_tsupport (slope_zero (slope_smooth (m := 1) h j) (slope_zero h1 z))
    unfold left; simp only [add_sub_cancel_right, z₀, z₁, z₂]; simp
  rw [← put_norm (-(t • d)) e]
  refine (Tracks.small (c := m * G) (R := r) (by positivity) (fun y => ?_) fun y hy => ?_).trans (le_of_eq (by show m * G * N = _; ring))
  · show ‖e (y - -(t • d))‖ ≤ _
    rw [he, sub_neg_eq_add]
    rcases le_or_gt ‖y‖ r with q | q
    · exact (big _).trans (mul_le_mul_of_nonneg_right (hm y q) G0)
    · rw [gone y q, norm_zero]; positivity
  · show e (y - -(t • d)) = 0
    rw [he, sub_neg_eq_add, gone y hy]

omit [Fintype I] in
/-- The slope of what depends on the size only. -/
theorem rise_size {f : ℝ → ℝ} {f' : ℝ} {o : I} {x : I → ℝ} (h : HasDerivAt f f' (x o)) (i : I) : rise i (fun x => f (x o)) x = f' * dir i o := by
  have a := coord o i x
  have h' : HasDerivAt f f' ((x + (0 : ℝ) • dir i) o) := by rwa [zero_smul, add_zero]
  exact (h'.comp 0 a).deriv

/-- The factors of the squares of the momenta: `c i` over the volume. `x o` is the logarithm of the size. -/
noncomputable def coef (o : I) (c : I → ℝ) (i j : I) (x : I → ℝ) : ℝ := if i = j then c i * Real.exp (-3 * x o) else 0

/-- The energies: matter at rest `M`, light `E` over the size, and `D`, which may be all that thins out faster. -/
noncomputable def total (o : I) (M E : ℝ) (D : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ := M + E * Real.exp (-x o) + D x

/-- The phase of the wave at the time `t`. -/
noncomputable def swing (o : I) (p M E t : ℝ) (x : I → ℝ) : ℝ := -(Real.exp (3 * x o) / (9 * p * t)) - M * t - 3 * E * t * Real.exp (-x o)

/-- How fast it changes. -/
noncomputable def swung (o : I) (p M E t : ℝ) (x : I → ℝ) : ℝ := Real.exp (3 * x o) / (9 * p * t ^ 2) - M - 3 * E * Real.exp (-x o)

/-- The speed of the logarithm of the size, for a size that goes as the time to the power `2/3`. -/
noncomputable def speed (o : I) (t : ℝ) : I → ℝ := (2 / (3 * t)) • up {o}

variable {o : I} {c : I → ℝ} {p M E : ℝ} {D : (I → ℝ) → ℝ}

theorem coef_smooth (i j : I) : ContDiff ℝ 1 (coef o c i j) := by
  unfold coef
  split_ifs
  · exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_apply ℝ ℝ o)))
  · exact contDiff_const

omit [DecidableEq I] in
theorem swing_smooth (t : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m (swing o p M E t) := by
  have e : ContDiff ℝ m fun x : I → ℝ => x o := contDiff_apply ℝ ℝ o
  exact (((Real.contDiff_exp.comp (contDiff_const.mul e)).div_const _).neg.sub contDiff_const).sub (contDiff_const.mul (Real.contDiff_exp.comp e.neg))

omit [Fintype I] in
theorem swing_rise (t : ℝ) (i : I) (x : I → ℝ) : rise i (swing o p M E t) x = (-(Real.exp (3 * x o) * 3 / (9 * p * t)) + 3 * E * t * Real.exp (-x o)) * dir i o := by
  refine rise_size (f := fun s => -(Real.exp (3 * s) / (9 * p * t)) - M * t - 3 * E * t * Real.exp (-s)) ?_ i
  have a : HasDerivAt (fun s : ℝ => Real.exp (3 * s)) (Real.exp (3 * x o) * 3) (x o) := by simpa using ((hasDerivAt_id (x o)).const_mul 3).exp
  have b : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-x o) * -1) (x o) := (hasDerivAt_neg (x o)).exp
  refine (((a.div_const (9 * p * t)).fun_neg.sub_const (M * t)).fun_sub (b.const_mul (3 * E * t))).congr_deriv ?_
  ring

theorem swing_drive (hc : c o = p) (p0 : p ≠ 0) {t : ℝ} (t0 : t ≠ 0) (i : I) : drive (coef o c) (swing o p M E t) i = fun x => (-(1 / (3 * t)) + 3 * p * E * t * Real.exp (-4 * x o)) * dir i o := funext fun x => by
  unfold drive
  have e : ∀ j, coef o c i j x * rise j (swing o p M E t) x = if i = j then c i * Real.exp (-3 * x o) * rise i (swing o p M E t) x else 0 := fun j => by
    unfold coef; split_ifs with h
    · rw [h]
    · rw [zero_mul]
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_ite_eq, if_pos (Finset.mem_univ i), swing_rise, dir_at]
  split_ifs with h
  · subst h
    rw [hc, mul_one, mul_one]
    have a : Real.exp (-3 * x o) * Real.exp (3 * x o) = 1 := by rw [← Real.exp_add]; simp
    have b : Real.exp (-3 * x o) * Real.exp (-x o) = Real.exp (-4 * x o) := by rw [← Real.exp_add]; ring_nf
    have : p * Real.exp (-3 * x o) * (-(Real.exp (3 * x o) * 3 / (9 * p * t)) + 3 * E * t * Real.exp (-x o)) = -(3 * p / (9 * p * t)) * (Real.exp (-3 * x o) * Real.exp (3 * x o)) + 3 * p * E * t * (Real.exp (-3 * x o) * Real.exp (-x o)) := by ring
    rw [this, a, b]
    field_simp; ring
  · ring

/-- **What stirs the wave.** All of it thins out fast enough. -/
theorem stirred (hc : c o = p) (p0 : 0 < p) {t : ℝ} (t0 : 0 < t) (x : I → ℝ) :
    stir (coef o c) (fun x => total o M E D x + swung o p M E t x) (swing o p M E t) (speed o t) x ≤ (3 * p + ∑ i, |c i|) * Real.exp (-3 * x o) + 18 * p * |E| * (t * Real.exp (-4 * x o)) + 9 * p * E ^ 2 * (t ^ 2 * Real.exp (-5 * x o)) + |D x| := by
  have d4 : HasDerivAt (fun s : ℝ => -(1 / (3 * t)) + 3 * p * E * t * Real.exp (-4 * s)) (3 * p * E * t * (Real.exp (-4 * x o) * -4)) (x o) := by
    have : HasDerivAt (fun s : ℝ => Real.exp (-4 * s)) (Real.exp (-4 * x o) * -4) (x o) := by simpa using ((hasDerivAt_id (x o)).const_mul (-4)).exp
    exact (this.const_mul _).const_add _
  have one : ∀ i, (∑ j, (|rise i (coef o c i j) x| + |coef o c i j x|)) + |2 * drive (coef o c) (swing o p M E t) i x + speed o t i| + |rise i (drive (coef o c) (swing o p M E t) i) x|
      = |c i| * Real.exp (-3 * x o) + if i = o then 3 * p * Real.exp (-3 * x o) + 18 * p * |E| * (t * Real.exp (-4 * x o)) else 0 := fun i => by
    have a : ∀ j, |rise i (coef o c i j) x| + |coef o c i j x| = if i = j then |c i| * Real.exp (-3 * x o) + (if i = o then 3 * p * Real.exp (-3 * x o) else 0) else 0 := fun j => by
      by_cases h : i = j
      · subst h
        have e : coef o c i i = fun x => c i * Real.exp (-3 * x o) := funext fun x => if_pos rfl
        have q : HasDerivAt (fun s : ℝ => c i * Real.exp (-3 * s)) (c i * (Real.exp (-3 * x o) * -3)) (x o) := by
          have : HasDerivAt (fun s : ℝ => Real.exp (-3 * s)) (Real.exp (-3 * x o) * -3) (x o) := by simpa using ((hasDerivAt_id (x o)).const_mul (-3)).exp
          exact this.const_mul _
        rw [if_pos rfl, e, rise_size q i, dir_at, abs_mul (c i), Real.abs_exp, add_comm]
        congr 1
        by_cases k : i = o
        · subst k
          rw [if_pos rfl, if_pos rfl, hc, mul_one, abs_mul, abs_mul, Real.abs_exp, abs_of_pos p0, show |(-3 : ℝ)| = 3 by norm_num]; ring
        · rw [if_neg k, if_neg fun q => k q.symm, mul_zero, abs_zero]
      · have e : coef o c i j = fun _ => 0 := funext fun x => if_neg h
        rw [if_neg h, e, show rise i (fun _ : I → ℝ => (0 : ℝ)) x = 0 from deriv_const _ _]; simp
    rw [Finset.sum_congr rfl fun j _ => a j, Finset.sum_ite_eq, if_pos (Finset.mem_univ i), swing_drive hc p0.ne' t0.ne', rise_size (f := fun s => (-(1 / (3 * t)) + 3 * p * E * t * Real.exp (-4 * s)) * dir i o) (d4.mul_const (dir i o)) i, dir_at]
    unfold speed up
    simp only [Pi.smul_apply, Finset.mem_singleton, smul_eq_mul]
    by_cases k : i = o
    · subst k
      simp only [if_true, mul_one]
      rw [show 2 * (-(1 / (3 * t)) + 3 * p * E * t * Real.exp (-4 * x i)) + 2 / (3 * t) = 6 * p * E * t * Real.exp (-4 * x i) by ring]
      simp only [abs_mul, Real.abs_exp, abs_of_pos p0, abs_of_pos t0, abs_neg, Nat.abs_ofNat]
      ring
    · simp only [if_neg k, if_neg fun q => k (Eq.symm q)]; simp
  have rest : total o M E D x + swung o p M E t x - ∑ i, rise i (swing o p M E t) x * drive (coef o c) (swing o p M E t) i x = D x - 9 * p * E ^ 2 * (t ^ 2 * Real.exp (-5 * x o)) := by
    have : ∀ i, rise i (swing o p M E t) x * drive (coef o c) (swing o p M E t) i x = if i = o then (-(Real.exp (3 * x o) * 3 / (9 * p * t)) + 3 * E * t * Real.exp (-x o)) * (-(1 / (3 * t)) + 3 * p * E * t * Real.exp (-4 * x o)) else 0 := fun i => by
      rw [swing_drive hc p0.ne' t0.ne', swing_rise, dir_at]
      by_cases k : i = o
      · rw [if_pos k, if_pos k.symm]; ring
      · rw [if_neg k, if_neg fun q => k q.symm]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_ite_eq', if_pos (Finset.mem_univ o)]
    have a : Real.exp (3 * x o) * Real.exp (-4 * x o) = Real.exp (-x o) := by rw [← Real.exp_add]; ring_nf
    have b : Real.exp (-x o) * Real.exp (-4 * x o) = Real.exp (-5 * x o) := by rw [← Real.exp_add]; ring_nf
    unfold total swung
    have : (-(Real.exp (3 * x o) * 3 / (9 * p * t)) + 3 * E * t * Real.exp (-x o)) * (-(1 / (3 * t)) + 3 * p * E * t * Real.exp (-4 * x o))
        = Real.exp (3 * x o) / (9 * p * t ^ 2) - E * (Real.exp (3 * x o) * Real.exp (-4 * x o)) - E * Real.exp (-x o) + 9 * p * E ^ 2 * t ^ 2 * (Real.exp (-x o) * Real.exp (-4 * x o)) := by
      have := p0.ne'; have := t0.ne'
      field_simp; ring
    rw [this, a, b]; ring
  unfold stir
  rw [rest, Finset.sum_congr rfl fun i _ => one i, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ o), ← Finset.sum_mul]
  have := abs_sub (D x) (9 * p * E ^ 2 * (t ^ 2 * Real.exp (-5 * x o)))
  rw [abs_of_nonneg (show 0 ≤ 9 * p * E ^ 2 * (t ^ 2 * Real.exp (-5 * x o)) by positivity)] at this
  linarith

/-! ### The path -/

section path
variable (g : State (volume : Measure (I → ℝ)))

/-- The state at the time `t`: the logarithm of the size has grown by `2/3` of the logarithm of the time. -/
noncomputable def goes (o : I) (p M E : ℝ) (g : State (volume : Measure (I → ℝ))) (t : ℝ) : State (volume : Measure (I → ℝ)) := carry (swing_smooth (o := o) (p := p) (M := M) (E := E) t (m := 0)).continuous (speed o t) g (t * Real.log t)

omit [Fintype I] in
theorem shift {t : ℝ} (t0 : t ≠ 0) : (t * Real.log t) • speed o t = (2 / 3 * Real.log t) • up {o} := by
  unfold speed; rw [smul_smul]; congr 1; field_simp

/-- How fast this state changes at every place. -/
noncomputable def quick (o : I) (p M E : ℝ) (g : (I → ℝ) → ℂ) (t : ℝ) (x : I → ℝ) : ℂ := pace (swing o p M E t) (speed o t) g (t * Real.log t) x + Complex.I * swung o p M E t x * ride (swing o p M E t) (speed o t) g (t * Real.log t) x

theorem goes_has {g : (I → ℝ) → ℂ} (h : ContDiff ℝ 1 g) {t : ℝ} (t0 : 0 < t) (x : I → ℝ) : HasDerivAt (fun t => ride (swing o p M E t) (speed o t) g (t * Real.log t) x) (quick o p M E g t x) t := by
  have a : HasDerivAt (fun t => ride (fun _ => 0) ((2 / 3 : ℝ) • up {o}) g (Real.log t) x) (t⁻¹ • pace (fun _ => 0) ((2 / 3 : ℝ) • up {o}) g (Real.log t) x) t := by
    have q := pace_has (S := fun _ : I → ℝ => (0 : ℝ)) ((2 / 3 : ℝ) • up {o}) h (Real.log t) x
    exact HasDerivAt.scomp (h := Real.log) t q (Real.hasDerivAt_log t0.ne')
  have b : HasDerivAt (fun t => -swing o p M E t x) (-swung o p M E t x) t := by
    have i : HasDerivAt (fun t : ℝ => t⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv t0.ne'
    have := (((i.const_mul (Real.exp (3 * x o) / (9 * p))).fun_neg.fun_sub ((hasDerivAt_id t).const_mul M)).fun_sub ((hasDerivAt_id t).const_mul (3 * E * Real.exp (-x o)))).fun_neg
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · unfold swung; rw [mul_one, mul_one, div_mul_eq_div_div _ _ (t ^ 2)]; ring
    · show -swing o p M E s x = -(-(Real.exp (3 * x o) / (9 * p) * s⁻¹) - M * s - 3 * E * Real.exp (-x o) * s)
      unfold swing; rw [div_mul_eq_div_div _ _ s]; ring
  refine ((a.fun_mul (phase_line b)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold quick pace ride
    rw [shift t0.ne', smul_smul, mul_comm (Real.log t)]
    simp only [neg_zero, phase_zero, mul_one, Complex.real_smul]
    have e : ∑ i, (speed o t i : ℂ) * slope i g (x - (2 / 3 * Real.log t) • up {o}) = (t⁻¹ : ℝ) * ∑ i, (((2 / 3 : ℝ) • up {o}) i : ℂ) * slope i g (x - (2 / 3 * Real.log t) • up {o}) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      unfold speed; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    rw [e]; push_cast; ring
  · filter_upwards [Ioi_mem_nhds t0] with s hs
    unfold ride
    rw [shift (ne_of_gt hs), smul_smul, mul_comm (Real.log s), neg_zero, phase_zero, mul_one]

theorem quick_cont {g : (I → ℝ) → ℂ} (h : ContDiff ℝ 1 g) : ContinuousOn (fun q : ℝ × (I → ℝ) => quick o p M E g q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have n : ∀ q ∈ (Set.Ioi 0 ×ˢ Set.univ : Set (ℝ × (I → ℝ))), q.1 ≠ 0 := fun q hq => (Set.mem_Ioi.mp hq.1).ne'
  have inv : ContinuousOn (fun q : ℝ × (I → ℝ) => q.1⁻¹) (Set.Ioi 0 ×ˢ Set.univ) := continuousOn_fst.inv₀ n
  have l : ContinuousOn (fun q : ℝ × (I → ℝ) => Real.log q.1) (Set.Ioi 0 ×ˢ Set.univ) := continuousOn_fst.log n
  have xo : ContinuousOn (fun q : ℝ × (I → ℝ) => q.2 o) (Set.Ioi 0 ×ˢ Set.univ) := ((continuous_apply o).comp continuous_snd).continuousOn
  have y : ContinuousOn (fun q : ℝ × (I → ℝ) => q.2 - (2 / 3 * Real.log q.1) • up {o}) (Set.Ioi 0 ×ˢ Set.univ) := continuousOn_snd.sub ((continuousOn_const.mul l).smul continuousOn_const)
  have g₁ := h.continuous.comp_continuousOn y
  have g₂ := fun i => (slope_smooth (m := 0) h i).continuous.comp_continuousOn y
  have e₃ : ContinuousOn (fun q : ℝ × (I → ℝ) => Real.exp (3 * q.2 o)) (Set.Ioi 0 ×ˢ Set.univ) := Real.continuous_exp.comp_continuousOn (continuousOn_const.mul xo)
  have e₁ : ContinuousOn (fun q : ℝ × (I → ℝ) => Real.exp (-q.2 o)) (Set.Ioi 0 ×ˢ Set.univ) := Real.continuous_exp.comp_continuousOn xo.neg
  have s : ContinuousOn (fun q : ℝ × (I → ℝ) => phase (-swing o p M E q.1 q.2)) (Set.Ioi 0 ×ˢ Set.univ) := by
    refine phase_cont.comp_continuousOn (ContinuousOn.neg ?_)
    refine ContinuousOn.congr (f := fun q : ℝ × (I → ℝ) => -(Real.exp (3 * q.2 o) / (9 * p) * q.1⁻¹) - M * q.1 - 3 * E * q.1 * Real.exp (-q.2 o)) (((((e₃.div_const _).mul inv).neg).sub (continuousOn_const.mul continuousOn_fst)).sub ((continuousOn_const.mul continuousOn_fst).mul e₁)) fun q _ => ?_
    unfold swing; rw [div_mul_eq_div_div _ _ q.1]; ring
  have w : ContinuousOn (fun q : ℝ × (I → ℝ) => swung o p M E q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) := by
    refine ContinuousOn.congr (f := fun q : ℝ × (I → ℝ) => Real.exp (3 * q.2 o) / (9 * p) * q.1⁻¹ ^ 2 - M - 3 * E * Real.exp (-q.2 o)) ((((e₃.div_const _).mul (inv.pow 2)).sub continuousOn_const).sub (continuousOn_const.mul e₁)) fun q _ => ?_
    unfold swung; rw [div_mul_eq_div_div _ _ (q.1 ^ 2)]; ring
  have v : ∀ i, ContinuousOn (fun q : ℝ × (I → ℝ) => ((speed o q.1 i : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := fun i => Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.congr (f := fun q : ℝ × (I → ℝ) => 2 / 3 * q.1⁻¹ * up {o} i) ((continuousOn_const.mul inv).mul continuousOn_const) fun q _ => by
    show 2 / (3 * q.1) * up {o} i = _
    rw [div_mul_eq_div_div]; ring)
  refine ContinuousOn.congr (f := fun q : ℝ × (I → ℝ) => -(∑ i, ((speed o q.1 i : ℝ) : ℂ) * slope i g (q.2 - (2 / 3 * Real.log q.1) • up {o})) * phase (-swing o p M E q.1 q.2) + Complex.I * swung o p M E q.1 q.2 * (g (q.2 - (2 / 3 * Real.log q.1) • up {o}) * phase (-swing o p M E q.1 q.2)))
    (((continuousOn_finset_sum _ fun i _ => (v i).mul (g₂ i)).neg.mul s).add ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn w)).mul (g₁.mul s))) fun q hq => ?_
  unfold quick pace ride; rw [shift (n q hq)]

variable {g}

/-- How fast this state changes, as a state. -/
noncomputable def quicks (h : ContDiff ℝ 1 g) (t : ℝ) : State (volume : Measure (I → ℝ)) :=
  paced (swing_smooth (o := o) (p := p) (M := M) (E := E) t (m := 0)).continuous (speed o t) g h (t * Real.log t) + Complex.I • mul (g := fun x => (swung o p M E t x : ℂ)) (by unfold swung; fun_prop) (goes o p M E g t)

theorem quicks_at (h : ContDiff ℝ 1 g) (t : ℝ) (x : I → ℝ) : quicks (o := o) (p := p) (M := M) (E := E) h t x = quick o p M E g t x := by
  show paced _ (speed o t) g h (t * Real.log t) x + Complex.I * (swung o p M E t x * ride _ _ _ _ _) = _
  rw [paced_at]; unfold quick; ring

theorem goes_path (h : ContDiff ℝ 1 g) {t : ℝ} (t0 : 0 < t) : HasDerivAt (goes o p M E g) (quicks (o := o) (p := p) (M := M) (E := E) h t) t := by
  obtain ⟨r, r0, hr⟩ := far g
  -- In a short while the state does not get far.
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := t / 2) (b := 2 * t)).exists_bound_of_continuousOn (f := fun s : ℝ => (2 / 3 * Real.log s) • (up {o} : I → ℝ)) ((continuousOn_const.mul (Real.continuousOn_log.mono fun s hs => (by linarith [hs.1] : 0 < s).ne')).smul continuousOn_const)
  refine Tracks.path (μ := (volume : Measure (I → ℝ))) (F := fun t => ride (swing o p M E t) (speed o t) g (t * Real.log t)) (F' := quick o p M E g) (a := 0) (R := r + K) (r := t / 2) t0 (fun _ _ _ => rfl) (quicks_at h t) (fun s hs x => goes_has h hs x) (quick_cont h) (half_pos t0) fun s hs x hx => ?_
  have hs := abs_lt.mp hs
  have k := hK s ⟨by linarith, by linarith⟩
  show g (x - (s * Real.log s) • speed o s) * _ = 0
  rw [shift (by linarith : (0 : ℝ) < s).ne', image_eq_zero_of_notMem_tsupport (hr _ (by
    have a := norm_sub_norm_le x ((2 / 3 * Real.log s) • up {o})
    linarith)), zero_mul]

end path

/-! ### What is left on the way -/

theorem left_more (P : I → I → (I → ℝ) → ℝ) (W w S : (I → ℝ) → ℝ) (d : I → ℝ) (g : (I → ℝ) → ℂ) (t : ℝ) (x : I → ℝ) : left P W S d g t x + Complex.I * w x * ride S d g t x = left P (fun x => W x + w x) S d g t x := by
  unfold left ride; push_cast; ring

omit [Fintype I] in
theorem coef_even (i j : I) (x : I → ℝ) : coef o c i j x = coef o c j i x := by
  unfold coef
  by_cases h : i = j
  · rw [h]
  · rw [if_neg h, if_neg fun q => h q.symm]

omit [Fintype I] [DecidableEq I] in
theorem total_cont (cD : Continuous D) : Continuous (total o M E D) := by unfold total; fun_prop

omit [Fintype I] in
/-- The place of the state at the time `t`. -/
theorem at_size (y : I → ℝ) (L : ℝ) : (y + (2 / 3 * L) • up {o}) o = y o + 2 / 3 * L := by
  show y o + 2 / 3 * L * up {o} o = _
  rw [up, if_pos (Finset.mem_singleton_self o), mul_one]

/-- **The error of the path** falls as the time to the power `-4/3`. -/
theorem falls {g : State (volume : Measure (I → ℝ))} (h : ContDiff ℝ 2 g) (hc : c o = p) (p0 : 0 < p) (cD : Continuous D) (gD : Grows D (up {o}) (-2)) :
    ∃ T B : ℝ, 1 ≤ T ∧ 0 ≤ B ∧ ∀ t, T ≤ t → ‖quicks (o := o) (p := p) (M := M) (E := E) (h.of_le one_le_two) t + Complex.I • fluxed (coef_smooth (o := o) (c := c)) (total_cont (o := o) (M := M) (E := E) cD) ⟨goes o p M E g t, carry_smooth (swing_smooth t) _ h _⟩‖ ≤ B * Real.exp (-(4 / 3) * Real.log t) := by
  obtain ⟨r, r0, hr⟩ := far g
  obtain ⟨C, C0, hC⟩ := left_le h hr
  obtain ⟨T, K, K0, hK⟩ := gD r
  have s0 : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let A := ((3 * p + ∑ i, |c i|) + 18 * p * |E| + 9 * p * E ^ 2) * Real.exp (5 * r) + K
  have A0 : 0 ≤ A := by positivity
  refine ⟨max 1 (Real.exp (3 / 2 * T)), C * A, le_max_left _ _, by positivity, fun t ht => ?_⟩
  have t1 : 1 ≤ t := (le_max_left _ _).trans ht
  have t0 : 0 < t := by linarith
  have L0 : 0 ≤ Real.log t := Real.log_nonneg t1
  have LT : T ≤ 2 / 3 * Real.log t := by
    have := (Real.le_log_iff_exp_le t0).mpr ((le_max_right _ _).trans ht); linarith
  rw [mul_assoc]
  refine hC (coef o c) (fun x => total o M E D x + swung o p M E t x) (swing o p M E t) (speed o t) (t * Real.log t) _ (by positivity) (fun y hy => ?_) _ fun x => ?_
  · refine (stirred hc p0 t0 _).trans ?_
    rw [shift t0.ne', at_size]
    have yo : -y o ≤ r := (neg_le_abs _).trans ((norm_le_pi_norm y o).trans hy)
    have e₃ : Real.exp (-3 * (y o + 2 / 3 * Real.log t)) ≤ Real.exp (5 * r) * Real.exp (-(4 / 3) * Real.log t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have e₄ : t * Real.exp (-4 * (y o + 2 / 3 * Real.log t)) ≤ Real.exp (5 * r) * Real.exp (-(4 / 3) * Real.log t) := by
      nth_rewrite 1 [← Real.exp_log t0]
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have e₅ : t ^ 2 * Real.exp (-5 * (y o + 2 / 3 * Real.log t)) ≤ Real.exp (5 * r) * Real.exp (-(4 / 3) * Real.log t) := by
      nth_rewrite 1 [← Real.exp_log t0]
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
    have d := hK _ LT y hy
    rw [show (-2 : ℝ) * (2 / 3 * Real.log t) = -(4 / 3) * Real.log t by ring] at d
    calc _ ≤ (3 * p + ∑ i, |c i|) * (Real.exp (5 * r) * Real.exp (-(4 / 3) * Real.log t)) + 18 * p * |E| * (Real.exp (5 * r) * Real.exp (-(4 / 3) * Real.log t)) + 9 * p * E ^ 2 * (Real.exp (5 * r) * Real.exp (-(4 / 3) * Real.log t)) + K * Real.exp (-(4 / 3) * Real.log t) := by gcongr
      _ = _ := by show _ = (((3 * p + ∑ i, |c i|) + 18 * p * |E| + 9 * p * E ^ 2) * Real.exp (5 * r) + K) * _; ring
  · show quicks _ t x + Complex.I * flux (coef o c) (total o M E D) (ride (swing o p M E t) (speed o t) g (t * Real.log t)) x = _
    rw [quicks_at, ← left_more, ← ride_flux coef_even (coef_smooth (o := o) (c := c)) (swing_smooth t) (speed o t) h]
    unfold quick; ring

/-- A power of the time that dies out. -/
theorem dies {k : ℝ} (k0 : 0 < k) : Tendsto (fun t : ℝ => Real.exp (-k * Real.log t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (Real.tendsto_log_atTop.const_mul_atTop_of_neg (by linarith))

theorem goes_norm (g : State (volume : Measure (I → ℝ))) (t : ℝ) : ‖goes o p M E g t‖ = ‖g‖ := carry_norm _ _ _ _

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J} {V : ℝ → J →ₗᵢ[ℂ] J}

/-- **The constraint nearly holds** in some states of finite length, as nearly as one likes. They are those that expand as Einstein's equations say for matter at rest. -/
theorem null (hc : c o = p) (p0 : 0 < p) (M0 : 0 ≤ M) (cD : Continuous D) (gD : Grows D (up {o}) (-2)) (e : Energy j (flux (coef o c) (total o M E D)) V) {ε : ℝ} (ε0 : 0 < ε) : ∃ x : Dom V, ‖x‖ = 1 ∧ ‖Generate.gen V x‖ ≤ ε := by
  have δ0 : 0 < ε / 4 := by positivity
  -- The right speed.
  obtain ⟨z, hz⟩ : ∃ z : ℝ, |Real.exp (3 * z) / (9 * p) - M| < ε / 4 := by
    rcases M0.eq_or_lt with h | h
    · refine ⟨Real.log (9 * p * (ε / 8)) / 3, ?_⟩
      rw [mul_div_cancel₀ _ (three_ne_zero), Real.exp_log (by positivity), ← h, sub_zero, mul_div_cancel_left₀ _ (by positivity), abs_of_pos (by positivity)]; linarith
    · refine ⟨Real.log (9 * p * M) / 3, ?_⟩
      rw [mul_div_cancel₀ _ (three_ne_zero), Real.exp_log (by positivity), mul_div_cancel_left₀ _ (by positivity), sub_self, abs_zero]; exact δ0
  have co : Continuous fun z : ℝ => |Real.exp (3 * z) / (9 * p) - M| := by fun_prop
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.isOpen_iff.mp (isOpen_lt co continuous_const) z hz
  obtain ⟨g, gs, g0, near⟩ := Origin.bump (fun _ : I => z) ρ0
  have N0 : 0 < ‖g‖ := norm_pos_iff.mpr g0
  have g1 : ContDiff ℝ 1 g := gs.of_le one_le_two
  obtain ⟨r, r0, hr⟩ := far g
  obtain ⟨T, B, T1, B0, fa⟩ := falls (M := M) (E := E) gs hc p0 cD gD
  let A := ∑ i, ‖sl i g g1‖
  have A0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have l₁ : ∀ᶠ t : ℝ in atTop, B * Real.exp (-(4 / 3) * Real.log t) < ε / 4 * ‖g‖ := by
    have := (dies (k := 4 / 3) (by norm_num)).const_mul B
    rw [mul_zero] at this; exact this.eventually_lt_const (by positivity)
  have l₂ : ∀ᶠ t : ℝ in atTop, 3 * |E| * Real.exp r * Real.exp (-(2 / 3) * Real.log t) < ε / 4 := by
    have := (dies (k := 2 / 3) (by norm_num)).const_mul (3 * |E| * Real.exp r)
    rw [mul_zero] at this; exact this.eventually_lt_const δ0
  have l₃ : ∀ᶠ t : ℝ in atTop, A * t⁻¹ < ε / 4 * ‖g‖ := by
    have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul A
    rw [mul_zero] at this; exact this.eventually_lt_const (by positivity)
  obtain ⟨t, ⟨⟨h₁, h₂⟩, h₃⟩, tT⟩ := (((l₁.and l₂).and l₃).and (eventually_ge_atTop T)).exists
  have t0 : 0 < t := by linarith
  let H : State (volume : Measure (I → ℝ)) := fluxed (coef_smooth (o := o) (c := c)) (total_cont (o := o) (M := M) (E := E) cD) ⟨goes o p M E g t, carry_smooth (swing_smooth t) _ gs _⟩
  have q₁ : ‖quicks (o := o) (p := p) (M := M) (E := E) g1 t + Complex.I • H‖ ≤ ε / 4 * ‖g‖ := (fa t tT).trans h₁.le
  have q₂ : ‖paced (swing_smooth (o := o) (p := p) (M := M) (E := E) t (m := 0)).continuous (speed o t) g g1 (t * Real.log t)‖ ≤ ε / 4 * ‖g‖ := by
    refine (paced_norm _ _ _ _ _).trans (le_trans ?_ h₃.le)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    unfold speed up
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / (3 * t))]
    have : |if i ∈ ({o} : Finset I) then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    refine (mul_le_of_le_one_right (by positivity) this).trans ?_
    rw [div_le_iff₀ (by positivity), show t⁻¹ * (3 * t) = 3 * (t⁻¹ * t) by ring, inv_mul_cancel₀ t0.ne']; norm_num
  have q₃ : ‖mul (g := fun x => (swung o p M E t x : ℂ)) (by unfold swung; fun_prop) (goes o p M E g t)‖ ≤ (ε / 4 + ε / 4) * ‖g‖ := by
    rw [← goes_norm (o := o) (p := p) (M := M) (E := E) g t]
    refine Coupled.mul_le _ _ (by positivity) fun x hx => ?_
    have hx' : g (x - (2 / 3 * Real.log t) • up {o}) ≠ 0 := fun q => hx (by
      show g (x - (t * Real.log t) • speed o t) * _ = 0
      rw [shift t0.ne', q, zero_mul])
    set y := x - (2 / 3 * Real.log t) • up {o} with hy
    have xy : x o = y o + 2 / 3 * Real.log t := by rw [← at_size, hy, sub_add_cancel]
    have a : |Real.exp (3 * y o) / (9 * p) - M| < ε / 4 := hρ (by
      rw [mem_ball]; exact (dist_le_pi_dist y (fun _ => z) o).trans_lt (near y hx'))
    have yr : -y o ≤ r := by
      have : ‖y‖ ≤ r := by
        by_contra h; exact hx' (image_eq_zero_of_notMem_tsupport (hr _ (not_le.mp h)))
      exact (neg_le_abs _).trans ((norm_le_pi_norm y o).trans this)
    have b : Real.exp (3 * x o) / (9 * p * t ^ 2) = Real.exp (3 * y o) / (9 * p) := by
      rw [xy, show 3 * (y o + 2 / 3 * Real.log t) = 3 * y o + (2 : ℕ) * Real.log t by push_cast; ring, Real.exp_add, Real.exp_nat_mul, Real.exp_log t0, mul_div_mul_right _ _ (by positivity)]
    have d : |3 * E * Real.exp (-x o)| ≤ 3 * |E| * Real.exp r * Real.exp (-(2 / 3) * Real.log t) := by
      rw [abs_mul, abs_mul, Real.abs_exp, Nat.abs_ofNat, mul_assoc (3 * |E|), ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [xy]; linarith)) (by positivity)
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold swung
    rw [b]
    exact (abs_sub _ _).trans (add_le_add a.le (d.trans h₂.le))
  have HN : ‖H‖ ≤ ε * ‖g‖ := by
    have a : ‖quicks (o := o) (p := p) (M := M) (E := E) g1 t‖ ≤ ε / 4 * ‖g‖ + (ε / 4 + ε / 4) * ‖g‖ := by
      refine (norm_add_le _ _).trans (add_le_add q₂ ?_)
      rw [norm_smul, Complex.norm_I, one_mul]; exact q₃
    have b := norm_sub_le (quicks (o := o) (p := p) (M := M) (E := E) g1 t + Complex.I • H) (quicks (o := o) (p := p) (M := M) (E := E) g1 t)
    rw [add_sub_cancel_left, norm_smul, Complex.norm_I, one_mul] at b
    linarith
  obtain ⟨x, hx, Hx⟩ := e.gen (f := goes o p M E g t) (g := H) (carry_smooth (swing_smooth t) _ gs _) fun _ => rfl
  have nx : ‖x‖ = ‖g‖ := by rw [← (ins V).norm_map, hx, j.norm_map, goes_norm]
  refine ⟨((‖g‖⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩
  · rw [norm_smul, nx, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ N0.ne']
  · rw [map_smul, norm_smul, Hx, j.norm_map, Complex.norm_real, norm_inv, norm_norm, inv_mul_le_iff₀ N0, mul_comm ‖g‖]
    exact HN

/-- **A state that never comes back**: it expands for ever. -/
theorem away (hc : c o = p) (p0 : 0 < p) (cD : Continuous D) (gD : Grows D (up {o}) (-2)) (m : Motion V) (e : Energy j (flux (coef o c) (total o M E D)) V) {ψ : Dom V →ₗ[ℂ] ℂ} (still : ∀ t x, ψ (move V m.add t x) = ψ x) : ∃ x : Dom V, Away V (ins V) x := by
  obtain ⟨g, gs, g0, -⟩ := Origin.bump (0 : I → ℝ) one_pos
  have g1 : ContDiff ℝ 1 g := gs.of_le one_le_two
  have N0 : 0 < ‖g‖ := norm_pos_iff.mpr g0
  obtain ⟨r, r0, hr⟩ := far g
  obtain ⟨T, B, T1, B0, fa⟩ := falls (M := M) (E := E) gs hc p0 cD gD
  have l : ∀ᶠ t : ℝ in atTop, 3 * B * Real.exp (-(1 / 3) * Real.log t) < ‖g‖ / 2 := by
    have := (dies (k := 1 / 3) (by norm_num)).const_mul (3 * B)
    rw [mul_zero] at this; exact this.eventually_lt_const (by positivity)
  obtain ⟨t₀, small, tT⟩ := (l.and (eventually_ge_atTop T)).exists
  have t1 : 0 < t₀ := by linarith
  have ch : ∀ t, ∃ x : Dom V, ins V x = j (goes o p M E g t) ∧ Generate.gen V x = j (fluxed (coef_smooth (o := o) (c := c)) (total_cont (o := o) (M := M) (E := E) cD) ⟨goes o p M E g t, carry_smooth (swing_smooth t) _ gs _⟩) := fun t => e.gen (carry_smooth (swing_smooth t) _ gs _) fun x => rfl
  choose u hu Hu using ch
  refine ⟨u t₀, Escapes.away (world m.none m.add m.cont still) (u := u) (v := fun t => j (quicks (o := o) (p := p) (M := M) (E := E) g1 t)) (t₀ := t₀) (T := t₀ * Real.exp (3 * (r + 1))) (r := ‖g‖ / 2) (δ := ‖g‖ / 2)
    (b := fun t => 3 * B * Real.exp (-(1 / 3) * Real.log t₀) - 3 * B * Real.exp (-(1 / 3) * Real.log t)) (b' := fun t => B * Real.exp (-(4 / 3) * Real.log t)) (fun t ht => ?_) (by simp) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (half_pos N0) fun t ht => ?_⟩
  · rw [show (fun t => ins V (u t)) = fun t => j (goes o p M E g t) from funext hu]
    exact (j.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (goes_path g1 (t1.trans_le ht))
  · have tp : 0 < t := t1.trans_le ht
    refine ((((((Real.hasDerivAt_log tp.ne').const_mul (-(1 / 3 : ℝ))).exp).const_mul (3 * B)).const_sub _).congr_deriv ?_)
    have a : Real.exp (-(4 / 3) * Real.log t) = Real.exp (-(1 / 3) * Real.log t) * t⁻¹ := by
      rw [← Real.exp_log (inv_pos.mpr tp), Real.log_inv, ← Real.exp_add]; ring_nf
    show _ = B * Real.exp (-(4 / 3) * Real.log t)
    rw [a]; ring
  · rw [Hu, ← map_smul, ← map_add, j.norm_map]
    exact fa t (tT.trans ht)
  · have : 0 ≤ 3 * B * Real.exp (-(1 / 3) * Real.log t) := by positivity
    show 3 * B * Real.exp (-(1 / 3) * Real.log t₀) - 3 * B * Real.exp (-(1 / 3) * Real.log t) ≤ _; linarith
  · have tp : 0 < t := (by positivity : 0 < t₀ * Real.exp (3 * (r + 1))).trans_le ht
    have far' : 3 * (r + 1) ≤ Real.log t - Real.log t₀ := by
      have := Real.log_le_log (by positivity) ht
      rw [Real.log_mul t1.ne' (Real.exp_pos _).ne', Real.log_exp] at this; linarith
    rw [← (ins V).norm_map, map_sub, hu, hu, ← map_sub, j.norm_map]
    have o' : ⟪goes o p M E g t, goes o p M E g t₀⟫_ℂ = 0 := by
      rw [inner_eq]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      show conj (g (x - (t * Real.log t) • speed o t) * _) * (g (x - (t₀ * Real.log t₀) • speed o t₀) * _) = 0
      rw [shift tp.ne', shift t1.ne']
      by_cases a : r < ‖x - (2 / 3 * Real.log t) • up {o}‖
      · rw [image_eq_zero_of_notMem_tsupport (hr _ a)]; simp
      · rw [image_eq_zero_of_notMem_tsupport (hr (x - (2 / 3 * Real.log t₀) • up {o}) ?_)]; · simp
        have q := norm_sub_le (x - (2 / 3 * Real.log t₀) • up {o}) (x - (2 / 3 * Real.log t) • up {o})
        have w : 2 / 3 * (Real.log t - Real.log t₀) ≤ ‖(x - (2 / 3 * Real.log t₀) • up {o}) - (x - (2 / 3 * Real.log t) • up {o})‖ := by
          refine le_trans (le_trans (le_of_eq ?_) (Real.le_norm_self _)) (norm_le_pi_norm ((x - (2 / 3 * Real.log t₀) • up {o}) - (x - (2 / 3 * Real.log t) • up {o})) o)
          show _ = (x o - 2 / 3 * Real.log t₀ * up {o} o) - (x o - 2 / 3 * Real.log t * up {o} o)
          rw [up, if_pos (Finset.mem_singleton_self o)]; ring
        linarith [not_lt.mp a]
    have q := norm_sub_sq (𝕜 := ℂ) (goes o p M E g t) (goes o p M E g t₀)
    rw [o', goes_norm, goes_norm] at q
    simp only [map_zero, mul_zero, sub_zero] at q
    nlinarith [norm_nonneg (goes o p M E g t - goes o p M E g t₀)]

/-! ### Time -/

variable [CompleteSpace J]

/-- **One sector is enough.** Let the energy operator do in one sector what the constraint of a flat universe without a cosmological constant says. There are states that never change, and in each of them almost all questions about the whole universe tell time and law for ever, and they tell one time. -/
theorem one (p0 : 0 < c o) (M0 : 0 ≤ M) (cD : Continuous D) (gD : Grows D (up {o}) (-2)) (m : Motion V) (e : Energy j (flux (coef o c) (total o M E D)) V) :
    (∃ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (move V m.add t x) = ψ x) ∧ Clocks V m := by
  obtain ⟨ψ, ψ0, still⟩ := unchanging m.none m.add m.cont fun _ ε0 => null rfl p0 M0 cD gD e ε0
  obtain ⟨x, hx⟩ := away rfl p0 cD gD m e still
  exact ⟨⟨ψ, ψ0, still⟩, m.clocks hx⟩

/-- **Time without a cosmological constant.** Space is flat, and there is no cosmological constant. `x o` is the logarithm of the size, and the other `x i` are fields without mass and the amounts by which space is stretched more in one direction than in another. There is any number of sectors, also infinitely many. In the sector `b` there is matter at rest `M b`, light `E b` over the size, and `D b`. In one sector `M b` is not below zero, and `D b` thins out at least as one over the square of the size.
    There is an energy operator. Whichever one takes, there are states that never change, and in each of them almost all questions tell time and law for ever, and they tell one time. -/
theorem emerges {B : Type*} {j : B → State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J} (s : Split j) (p0 : 0 < c o) {M E : B → ℝ} {D : B → (I → ℝ) → ℝ} (cD : ∀ b, Continuous (D b)) {b₀ : B} (M0 : 0 ≤ M b₀) (gD : Grows (D b₀) (up {o}) (-2)) :
    (∃ V, ∀ b, Energy (j b) (flux (coef o c) (total o (M b) (E b) (D b))) V) ∧
    ∀ (V : ℝ → J →ₗᵢ[ℂ] J) (m : Motion V), (∀ b, Energy (j b) (flux (coef o c) (total o (M b) (E b) (D b))) V) → (∃ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (move V m.add t x) = ψ x) ∧ Clocks V m := by
  refine ⟨?_, fun V m e => one p0 M0 (cD b₀) gD m (e b₀)⟩
  obtain ⟨V, V0, Va, Vc, d⟩ := exists_all s (fun b => fluxed (coef_smooth (o := o) (c := c)) (total_cont (o := o) (M := M b) (E := E b) (cD b))) (fun b => fluxed_swap coef_even _ _) fun b f => Kasner.ext fun x => by
    show flux (coef o c) (total o (M b) (E b) (D b)) (fun x => conj (f.1 x)) x = conj (flux (coef o c) (total o (M b) (E b) (D b)) f.1 x)
    exact flux_mirror f.1 x
  refine ⟨V, fun b => ⟨V0, Va, Vc, fun f g fs hg => ?_⟩⟩
  have := d b ⟨f, fs⟩
  rwa [show fluxed (coef_smooth (o := o) (c := c)) (total_cont (o := o) (M := M b) (E := E b) (cD b)) ⟨f, fs⟩ = g from Kasner.ext fun x => (hg x).symm] at this

/-- **A flat universe with matter at rest, light as a quantum field with all its waves, and one field without mass**, with `8πG = 1` and no cosmological constant. Its size goes as the time to the power `2/3`. -/
theorem light {W : Type*} (ω : W → ℝ) (E₀ : ℝ) {j : (W →₀ ℕ) → State (volume : Measure (Fin 2 → ℝ)) →ₗᵢ[ℂ] J} (s : Split j) {M : ℝ} (M0 : 0 ≤ M) :
    let rule := fun n => flux (coef 0 ![1 / 12, -1 / 2]) (total 0 M (load ω E₀ n) fun _ => 0)
    (∃ V, ∀ n, Energy (j n) (rule n) V) ∧
    ∀ (V : ℝ → J →ₗᵢ[ℂ] J) (m : Motion V), (∀ n, Energy (j n) (rule n) V) → (∃ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (move V m.add t x) = ψ x) ∧ Clocks V m :=
  emerges s (by norm_num) (M := fun _ => M) (D := fun _ _ => 0) (fun _ => continuous_const) (b₀ := 0) M0 Grows.zero

#print axioms stirred
#print axioms falls
#print axioms away
#print axioms one
#print axioms emerges
#print axioms light
end Slowing
