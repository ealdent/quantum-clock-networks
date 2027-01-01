import Extent

/- Heavy fields at rest in a growing universe, as states. The state is carried along with the sizes, and what is left of the constraint has a finite sum. So some state never comes back. -/
namespace Massive
open Kasner MeasureTheory Filter Metric Typical Bare Beats Flight Founded Drift Hubble Rescale Tame Mass Heavy Residue Solved Generate Byparts Extent
open scoped Topology InnerProductSpace ComplexConjugate

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] (a : K → I → ℝ)

omit [DecidableEq I] [DecidableEq K] in
theorem fit_smooth {f : (I ⊕ K → ℝ) → ℂ} (h : ContDiff ℝ 2 f) : ContDiff ℝ 2 (fit a f) := by
  have r : ContDiff ℝ 2 (root a : (I ⊕ K → ℝ) → ℝ) := (contDiff_const.mul (ContDiff.sum fun k _ => (gain_smooth a k).comp low_smooth)).exp
  have w : ContDiff ℝ 2 (swell a : (I ⊕ K → ℝ) → I ⊕ K → ℝ) := contDiff_pi.mpr fun b => by
    rcases b with i | k
    · exact contDiff_apply ℝ ℝ _
    · exact ((gain_smooth a k).comp low_smooth).exp.mul (contDiff_apply ℝ ℝ _)
  exact (coe_smooth r).mul (h.comp w)

/-- The change of the quantities, as a map of states. -/
noncomputable def fitted : State (volume : Measure (I ⊕ K → ℝ)) →ₗᵢ[ℂ] State (volume : Measure (I ⊕ K → ℝ)) where
  toFun := fits a
  map_add' f g := Kasner.ext fun x => by show (root a x : ℂ) * (f (swell a x) + g (swell a x)) = root a x * f (swell a x) + root a x * g (swell a x); ring
  map_smul' z f := Kasner.ext fun x => by show (root a x : ℂ) * (z * f (swell a x)) = z * (root a x * f (swell a x)); ring
  norm_map' := fits_norm a

omit [DecidableEq I] [Fintype K] in
theorem all_even {P : I → I → (I → ℝ) → ℝ} (even : ∀ i j x, P i j x = P j i x) : ∀ b c (x : I ⊕ K → ℝ), all a P b c x = all a P c b x := fun b c x => by
  rcases b with i | k <;> rcases c with j | l
  · exact even i j _
  · rfl
  · rfl
  · show (if k = l then _ else (0 : ℝ)) = if l = k then _ else 0
    by_cases h : k = l
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]

omit [DecidableEq I] in
theorem all_smooth {P : I → I → (I → ℝ) → ℝ} (sP : ∀ i j, ContDiff ℝ 1 (P i j)) : ∀ b c, ContDiff ℝ 1 (all a P b c : (I ⊕ K → ℝ) → ℝ) := fun b c => by
  rcases b with i | k <;> rcases c with j | l
  · exact (sP i j).comp low_smooth
  · exact contDiff_const
  · exact contDiff_const
  · show ContDiff ℝ 1 fun x : I ⊕ K → ℝ => if k = l then -(1 / 2) * Real.exp (-2 * gain a k (low x)) else 0
    split_ifs
    · exact contDiff_const.mul (contDiff_const.mul ((gain_smooth a k).comp low_smooth)).exp
    · exact contDiff_const

/-- **What has to hold for the path.** The factors `P`, the energies `W` in the scaled fields, the phase `S`, the velocity `d` of the sizes and the shapes `ζ` of the fields at rest. What is left of the constraint dies out faster than every power of the time. -/
structure Sails (P : I → I → (I → ℝ) → ℝ) (W : (I ⊕ K → ℝ) → ℝ) (S : (I → ℝ) → ℝ) (d : I → ℝ) (ζ : K → ℂ) : Prop where
  even : ∀ i j x, P i j x = P j i x
  factor : ∀ i j, ContDiff ℝ 1 (P i j)
  cont : Continuous W
  phase : ContDiff ℝ 2 S
  moves : d ≠ 0
  pos : ∀ k, 0 < (ζ k).re
  fast : ∀ g : (I → ℝ) → ℂ, ContDiff ℝ 2 g → HasCompactSupport g → ∀ r, Fast r d (waste a P W S d g ζ)

variable {a} {P : I → I → (I → ℝ) → ℝ} {W : (I ⊕ K → ℝ) → ℝ} {S : (I → ℝ) → ℝ} {d : I → ℝ} {ζ : K → ℂ}

/-! ### The state that is carried along -/

/-- The state at the time `max t 1`. -/
noncomputable def sail (cS : Continuous S) (d : I → ℝ) (ζ : K → ℂ) (g : State (volume : Measure (I → ℝ))) (t : ℝ) : State (volume : Measure (I ⊕ K → ℝ)) := both cS (put (max t 1 • d) g) (calm ζ t)

omit [DecidableEq I] [DecidableEq K] in
theorem sail_at (cS : Continuous S) (g : State (volume : Measure (I → ℝ))) (t : ℝ) (y : I ⊕ K → ℝ) : sail cS d ζ g t y = ship g d ζ (max t 1) y * turned S y := by
  show g _ * (_ * _) * _ = g _ * (_ * _) * _
  rfl

omit [DecidableEq I] [DecidableEq K] in
theorem sail_norm (cS : Continuous S) (g : State (volume : Measure (I → ℝ))) (t : ℝ) : ‖sail cS d ζ g t‖ = ‖g‖ * ‖calm ζ t‖ := by
  unfold sail; rw [both_norm, put_norm]

omit [DecidableEq I] [DecidableEq K] in
theorem sail_smooth (sS : ContDiff ℝ 2 S) {g : State (volume : Measure (I → ℝ))} (h : ContDiff ℝ 2 g) (t : ℝ) : ContDiff ℝ 2 (sail sS.continuous d ζ g t) := by
  rw [show (sail sS.continuous d ζ g t : (I ⊕ K → ℝ) → ℂ) = fun y => ship g d ζ (max t 1) y * turned S y from funext (sail_at _ g t)]
  exact (ship_smooth h d ζ _).mul (turned_smooth sS)

section edge
variable {g : (I → ℝ) → ℂ} {r t : ℝ} (hr : ∀ x, r < ‖x‖ → x ∉ tsupport g) {y : I ⊕ K → ℝ} (h : Far r d t y)

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
theorem beyond (t0 : 0 < t) {k : K} (hk : t < |y (Sum.inr k)|) : table =ᶠ[𝓝 (t⁻¹ • high y)] 0 := by
  have : 1 < |(t⁻¹ • high y) k| := by
    rw [show (t⁻¹ • high y) k = t⁻¹ * y (Sum.inr k) from rfl, abs_mul, abs_of_pos (inv_pos.mpr t0), ← div_eq_inv_mul, one_lt_div t0]; exact hk
  filter_upwards [(continuous_abs.comp (continuous_apply k)).continuousAt.eventually (lt_mem_nhds this)] with z hz
  exact table_zero (k := k) (le_of_lt hz)

omit [DecidableEq I] [Fintype K] [DecidableEq K] in
theorem past {i : I} (hi : r < |y (Sum.inl i) - t * d i|) : r < ‖low y - t • d‖ := lt_of_lt_of_le hi (norm_le_pi_norm (low y - t • d) i)

include hr h

omit [DecidableEq I] [DecidableEq K] in
theorem ship_far (t0 : 0 < t) : ship g d ζ t y = 0 := by
  unfold ship
  rcases h with ⟨i, hi⟩ | ⟨k, hk⟩
  · rw [image_eq_zero_of_notMem_tsupport (hr _ (past hi)), zero_mul]
  · rw [(beyond t0 hk).eq_of_nhds]; simp

omit [DecidableEq K] in
theorem goes_far (sg : ContDiff ℝ 1 g) (t0 : 0 < t) : goes g d ζ t y = 0 := by
  unfold goes
  rcases h with ⟨i, hi⟩ | ⟨k, hk⟩
  · rw [Finset.sum_congr rfl fun j _ => by rw [image_eq_zero_of_notMem_tsupport (slope_zero (i := j) sg (hr _ (past hi)))]]; simp
  · rw [(beyond t0 hk).eq_of_nhds]; simp

omit [DecidableEq I] in
theorem widens_far (t0 : 0 < t) : widens g d ζ t y = 0 := by
  unfold widens
  rcases h with ⟨i, hi⟩ | ⟨k, hk⟩
  · rw [image_eq_zero_of_notMem_tsupport (hr _ (past hi)), zero_mul]
  · rw [Finset.sum_congr rfl fun l _ => by rw [(slope_null (beyond t0 hk) l).eq_of_nhds]]; simp

theorem law_far (t0 : 0 < t) : Rescale.law a P W (fun y => ship g d ζ t y * turned S y) y = 0 := law_null a (by
  filter_upwards [(far_open r d t).mem_nhds h] with z hz
  rw [ship_far hr hz t0, zero_mul]; rfl)

theorem waste_far (c : Sails a P W S d ζ) (sg : ContDiff ℝ 2 g) (t0 : 0 < t) : waste a P W S d g ζ t y = 0 := by
  have := waste_law a c.even c.factor c.phase W sg d ζ t y
  rw [goes_far hr h (sg.of_le one_le_two) t0, widens_far hr h t0, law_far hr h t0] at this
  simp only [add_zero, zero_mul, mul_zero] at this
  refine (mul_eq_zero.mp this.symm).resolve_right fun q => ?_
  have := phase_norm (-S (low y))
  rw [show phase (-S (low y)) = 0 from q, norm_zero] at this
  exact zero_ne_one this

end edge

theorem one_le (t : ℝ) : 0 < max t 1 := lt_of_lt_of_le one_pos (le_max_right t 1)

/-- How the state changes because the sizes grow. -/
noncomputable def drift (cS : Continuous S) (d : I → ℝ) (ζ : K → ℂ) (g : State (volume : Measure (I → ℝ))) (h : ContDiff ℝ 1 g) (t : ℝ) : State (volume : Measure (I ⊕ K → ℝ)) := ∑ i, (-(d i : ℂ)) • sail cS d ζ (sl i g h) t

omit [DecidableEq I] in
omit [Fintype I] in
theorem sum_state' (F : Finset I) {B : Type*} [Fintype B] (G : I → State (volume : Measure (B → ℝ))) (x : B → ℝ) : (∑ i ∈ F, G i) x = ∑ i ∈ F, G i x := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert a F ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_at, ih]

omit [DecidableEq K] in
theorem drift_at (cS : Continuous S) (g : State (volume : Measure (I → ℝ))) (h : ContDiff ℝ 1 g) (t : ℝ) (y : I ⊕ K → ℝ) : drift cS d ζ g h t y = goes g d ζ (max t 1) y * turned S y := by
  unfold drift goes
  rw [sum_state', neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show -(d i : ℂ) * sail cS d ζ (sl i g h) t y = _
  rw [sail_at]; unfold ship
  show -(d i : ℂ) * (slope i g _ * _ * _) = _
  ring

omit [DecidableEq K] in
theorem drift_norm (cS : Continuous S) (g : State (volume : Measure (I → ℝ))) (h : ContDiff ℝ 1 g) (t : ℝ) : ‖drift cS d ζ g h t‖ ≤ (∑ i, |d i| * ‖sl i g h‖) * ‖calm ζ t‖ := by
  rw [Finset.sum_mul]
  exact norm_sum_le_of_le _ fun i _ => by rw [norm_smul, sail_norm, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_assoc]

omit [DecidableEq I] [DecidableEq K] in
theorem ship_cont {t : ℝ} (g : State (volume : Measure (I → ℝ))) : Continuous (ship g d ζ t) := by
  have c₁ := g.2.1
  have c₂ : Continuous (table (K := K)) := table_smooth.continuous
  have c₃ : Continuous (bell (I := I) ζ) := (bell_smooth (m := 0)).continuous
  have c₄ := low_cont (I := I) (K := K)
  have c₅ := high_cont (I := I) (K := K)
  unfold ship; fun_prop

omit [DecidableEq I] [DecidableEq K] in
theorem turned_cont (cS : Continuous S) : Continuous (turned (K := K) S) := phase_cont.comp (cS.comp low_cont).neg

omit [DecidableEq I] in
theorem widens_cont {g : (I → ℝ) → ℂ} (cg : Continuous g) (d : I → ℝ) (ζ : K → ℂ) : ContinuousOn (fun q : ℝ × (I ⊕ K → ℝ) => widens g d ζ q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have c₂ : ∀ k, Continuous (slope k (table (K := K))) := fun k => (slope_smooth (m := 1) table_smooth k).continuous
  have c₃ : Continuous (bell (I := I) ζ) := (bell_smooth (m := 0)).continuous
  have c₄ := low_cont (I := I) (K := K)
  have c₅ := high_cont (I := I) (K := K)
  have i : ContinuousOn (fun q : ℝ × (I ⊕ K → ℝ) => q.1⁻¹) (Set.Ioi 0 ×ˢ Set.univ) := continuousOn_fst.inv₀ fun q hq => ne_of_gt hq.1
  have i' : ContinuousOn (fun q : ℝ × (I ⊕ K → ℝ) => ((q.1⁻¹ : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := Complex.continuous_ofReal.comp_continuousOn i
  unfold widens
  refine ContinuousOn.mul (by fun_prop) (continuousOn_finset_sum _ fun k _ => (i'.mul (i'.mul (ContinuousOn.mul (by fun_prop) (((c₂ k).comp_continuousOn (i.smul (by fun_prop))).mul (by fun_prop))))).neg)

omit [DecidableEq K] in
theorem goes_cont {g : (I → ℝ) → ℂ} (sg : ContDiff ℝ 1 g) (d : I → ℝ) (ζ : K → ℂ) : ContinuousOn (fun q : ℝ × (I ⊕ K → ℝ) => goes g d ζ q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have c₁ : ∀ k, Continuous (slope k g) := fun k => (slope_smooth (m := 0) sg k).continuous
  have c₂ : Continuous (table (K := K)) := table_smooth.continuous
  have c₃ : Continuous (bell (I := I) ζ) := (bell_smooth (m := 0)).continuous
  have c₄ := low_cont (I := I) (K := K)
  have c₅ := high_cont (I := I) (K := K)
  have i : ContinuousOn (fun q : ℝ × (I ⊕ K → ℝ) => q.1⁻¹) (Set.Ioi 0 ×ˢ Set.univ) := continuousOn_fst.inv₀ fun q hq => ne_of_gt hq.1
  unfold goes
  exact ContinuousOn.mul (by fun_prop) ((c₂.comp_continuousOn (i.smul (by fun_prop))).mul (by fun_prop))

/-- How the state changes because the cut widens. -/
noncomputable def ebb (cS : Continuous S) (d : I → ℝ) (ζ : K → ℂ) (g : State (volume : Measure (I → ℝ))) (t : ℝ) : State (volume : Measure (I ⊕ K → ℝ)) :=
  ⟨fun y => widens g d ζ (max t 1) y * turned S y, by
    have := (widens_cont g.2.1 d ζ).comp_continuous (f := fun y : I ⊕ K → ℝ => (max t 1, y)) (by fun_prop) fun y => ⟨one_le t, trivial⟩
    exact this.mul (turned_cont cS), by
    obtain ⟨r, r0, hr⟩ := far g
    exact out r0 (one_le t).le fun y hy => by rw [widens_far hr hy (one_le t), zero_mul]⟩

/-- The constraint on the state. -/
noncomputable def lawed (c : Sails a P W S d ζ) {g : State (volume : Measure (I → ℝ))} (h : ContDiff ℝ 2 g) (t : ℝ) : State (volume : Measure (I ⊕ K → ℝ)) :=
  ⟨Rescale.law a P W (sail c.phase.continuous d ζ g t), law_cont a c.factor c.cont (sail_smooth c.phase h t), by
    obtain ⟨r, r0, hr⟩ := far g
    rw [show (sail c.phase.continuous d ζ g t : (I ⊕ K → ℝ) → ℂ) = fun y => ship g d ζ (max t 1) y * turned S y from funext (sail_at _ g t)]
    exact out r0 (one_le t).le fun y hy => law_far hr hy (one_le t)⟩

omit [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] in
theorem turned_norm (y : I ⊕ K → ℝ) : ‖turned S y‖ = 1 := phase_norm _

/-- **What is left of the constraint has a finite sum**, and the cut costs nothing at late times. -/
theorem finite (c : Sails a P W S d ζ) {g : State (volume : Measure (I → ℝ))} (h : ContDiff ℝ 2 g) : ∃ T B : ℝ, 1 ≤ T ∧ 0 ≤ B ∧ ∀ t, T ≤ t →
    ‖drift c.phase.continuous d ζ g (h.of_le one_le_two) t + ebb c.phase.continuous d ζ g t + Complex.I • lawed c h t‖ ≤ B / t ^ 2 ∧ ‖ebb c.phase.continuous d ζ g t‖ ≤ B / t ^ 2 := by
  obtain ⟨r, r0, hr⟩ := far g
  obtain ⟨T, B, T1, B0, b⟩ := swift (c.fast g h g.2.2 r)
  obtain ⟨T', B', T1', B0', b'⟩ := swift (widens_fast c.pos h g.2.2 d r)
  refine ⟨max T T', B + B', T1.trans (le_max_left _ _), by positivity, fun t ht => ?_⟩
  have t1 : 1 ≤ t := T1.trans ((le_max_left _ _).trans ht)
  have t0 : 0 < t := by linarith
  have m : max t 1 = t := max_eq_left t1
  have up : ∀ {b x y : ℝ}, 0 ≤ y → b ≤ x / t ^ 2 → b ≤ (x + y) / t ^ 2 := fun {b x y} y0 q => q.trans (by gcongr; linarith)
  have v : ∀ y, (drift c.phase.continuous d ζ g (h.of_le one_le_two) t + ebb c.phase.continuous d ζ g t + Complex.I • lawed c h t) y = waste a P W S d g ζ t y * turned S y := fun y => by
    show drift c.phase.continuous d ζ g _ t y + widens g d ζ (max t 1) y * turned S y + Complex.I * Rescale.law a P W (sail c.phase.continuous d ζ g t) y = _
    rw [drift_at, show (sail c.phase.continuous d ζ g t : (I ⊕ K → ℝ) → ℂ) = fun y => ship g d ζ (max t 1) y * turned S y from funext (sail_at _ g t), m, ← add_mul]
    exact waste_law a c.even c.factor c.phase W h d ζ t y
  have w : ∀ y, ebb c.phase.continuous d ζ g t y = widens g d ζ t y * turned S y := fun y => by
    show widens g d ζ (max t 1) y * turned S y = _; rw [m]
  constructor
  · exact up B0' (b t ((le_max_left _ _).trans ht) _ (fun y hy => by rw [v, waste_far hr hy c h t0, zero_mul]) fun y => by rw [v, norm_mul, turned_norm, mul_one])
  · rw [add_comm B]
    exact up B0 (b' t ((le_max_right _ _).trans ht) _ (fun y hy => by rw [w, widens_far hr hy t0, zero_mul]) fun y => by rw [w, norm_mul, turned_norm, mul_one])

/-- The path of the state. -/
theorem sail_path (sS : ContDiff ℝ 2 S) {g : State (volume : Measure (I → ℝ))} (h : ContDiff ℝ 2 g) {t : ℝ} (t1 : 1 < t) : HasDerivAt (sail sS.continuous d ζ g) (drift sS.continuous d ζ g (h.of_le one_le_two) t + ebb sS.continuous d ζ g t) t := by
  obtain ⟨r, r0, hr⟩ := far g
  have cT := (turned_cont (K := K) sS.continuous)
  refine Tracks.path (μ := (volume : Measure (I ⊕ K → ℝ))) (F := fun t y => ship g d ζ t y * turned S y) (F' := fun t y => (goes g d ζ t y + widens g d ζ t y) * turned S y) (a := 1) (R := r + (t + 1) * ‖d‖ + (t + 1)) (r := 1) t1
    (fun s hs y => by rw [sail_at, max_eq_left hs.le]) (fun y => ?_) (fun s hs y => (ship_has h d ζ (by linarith) y).mul_const _) ?_ one_pos fun s hs y hy => ?_
  · show drift sS.continuous d ζ g _ t y + widens g d ζ (max t 1) y * turned S y = _
    rw [drift_at, max_eq_left t1.le, ← add_mul]
  · refine ContinuousOn.mul (((goes_cont (h.of_le one_le_two) d ζ).add (widens_cont g.2.1 d ζ)).mono ?_) (by fun_prop)
    exact Set.prod_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl
  · have q := abs_lt.mp hs
    have s0 : 0 < s := by linarith
    have : Far r d s y := far_of r0 s0.le (lt_of_le_of_lt (by have := norm_nonneg d; nlinarith) hy)
    show ship g d ζ s y * turned S y = 0
    rw [ship_far hr this s0, zero_mul]

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {j : State (volume : Measure (I ⊕ K → ℝ)) →ₗᵢ[ℂ] J} {Ŵ : (I ⊕ K → ℝ) → ℝ}

/-- The states of the path, for any energy operator. -/
theorem reach (c : Sails a P W S d ζ) (eW : ∀ x, Ŵ x = W (swell a x)) {V : ℝ → J →ₗᵢ[ℂ] J} (e : Energy j (flux (all a P) Ŵ) V) {g : State (volume : Measure (I → ℝ))} (h : ContDiff ℝ 2 g) (t : ℝ) :
    ∃ x : Dom V, ins V x = j (fitted a (sail c.phase.continuous d ζ g t)) ∧ gen V x = j (fitted a (lawed c h t)) :=
  e.gen (f := fitted a (sail c.phase.continuous d ζ g t)) (g := fitted a (lawed c h t)) (fit_smooth a (sail_smooth c.phase h t)) fun x => (fit_flux a c.factor eW (sail_smooth c.phase h t) x).symm

/-- **The motion `V` nearly follows the path.** The states of the path, as states of the universe by way of `Φ`, are ones on which the energy operator is defined, and it does to them what the constraint says, but for something that has a finite sum. -/
def Reach (c : Sails a P W S d ζ) (V : ℝ → J →ₗᵢ[ℂ] J) (Φ : State (volume : Measure (I ⊕ K → ℝ)) →ₗᵢ[ℂ] J) : Prop :=
  ∀ (g : State (volume : Measure (I → ℝ))) (h : ContDiff ℝ 2 g), ∃ (u : ℝ → Dom V) (T B : ℝ), 0 ≤ B ∧ (∀ t, ins V (u t) = Φ (sail c.phase.continuous d ζ g t)) ∧ ∀ t, T ≤ t → ‖gen V (u t) - Φ (lawed c h t)‖ ≤ B / t ^ 2

/-- For one energy operator of the constraint itself there is nothing else. -/
theorem reaches (c : Sails a P W S d ζ) (eW : ∀ x, Ŵ x = W (swell a x)) {V : ℝ → J →ₗᵢ[ℂ] J} (e : Energy j (flux (all a P) Ŵ) V) : Reach c V (j.comp (fitted a)) := fun g h => by
  choose u hu Hu using reach c eW e h
  exact ⟨u, 0, 0, le_rfl, hu, fun t _ => by
    show ‖_ - j (fitted a (lawed c h t))‖ ≤ _
    rw [Hu, sub_self, norm_zero, zero_div]⟩

variable {V : ℝ → J →ₗᵢ[ℂ] J} {Φ : State (volume : Measure (I ⊕ K → ℝ)) →ₗᵢ[ℂ] J}

/-- **Some state never comes back**, whatever the energy operator. -/
theorem away (c : Sails a P W S d ζ) (re : Reach c V Φ) {U : ℝ → Dom V → Dom V} {ψ : Dom V →ₗ[ℂ] ℂ} (wo : World V (ins V) U (gen V) ψ) : ∃ x : Dom V, Away V (ins V) x := by
  obtain ⟨g, gs, g0, -⟩ := Origin.bump (0 : I → ℝ) one_pos
  have g1 : ContDiff ℝ 1 g := gs.of_le one_le_two
  obtain ⟨T₁, B₁, T1, B₁0, fa'⟩ := finite c gs
  obtain ⟨u, T₂, B₂, B₂0, hu, Hu⟩ := re g gs
  obtain ⟨T, hT⟩ : ∃ T, T = max T₁ T₂ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = B₁ + B₂ := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  let v : ℝ → State (volume : Measure (I ⊕ K → ℝ)) := fun t => drift c.phase.continuous d ζ g g1 t + ebb c.phase.continuous d ζ g t
  have fa : ∀ t, T ≤ t → ‖Φ (v t) + Complex.I • gen V (u t)‖ ≤ B / t ^ 2 := fun t ht => by
    rw [hT] at ht
    have e : Φ (v t) + Complex.I • gen V (u t) = Φ (v t + Complex.I • lawed c gs t) + Complex.I • (gen V (u t) - Φ (lawed c gs t)) := by
      rw [map_add Φ (v t), map_smul, smul_sub]; abel
    rw [e, hB, add_div]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Φ.norm_map]; exact (fa' t ((le_max_left _ _).trans ht)).1
    · rw [norm_smul, Complex.norm_I, one_mul]; exact Hu t ((le_max_right _ _).trans ht)
  obtain ⟨r, r0, hr⟩ := far g
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖g‖ * ‖calm ζ 1‖ := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; exact mul_pos (norm_pos_iff.mpr g0) (calm_pos ζ)
  have big : ∀ t, ρ ≤ ‖sail c.phase.continuous d ζ g t‖ := fun t => by
    rw [sail_norm, hρ]; exact mul_le_mul_of_nonneg_left (calm_norm ζ t) (norm_nonneg _)
  obtain ⟨t₀, h₁, h₂, h₃⟩ : ∃ t₀, T ≤ t₀ ∧ 2 ≤ t₀ ∧ 2 * B / ρ ≤ t₀ := ⟨max (max T 2) (2 * B / ρ), (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  have t1 : 0 < t₀ := by linarith
  have tB : B / t₀ ≤ ρ / 2 := by
    rw [div_le_iff₀ t1]
    rw [div_le_iff₀ ρ0] at h₃
    linarith
  have D0 : 0 < ‖d‖ := norm_pos_iff.mpr c.moves
  refine ⟨u t₀, Escapes.away wo (u := u) (v := fun t => Φ (v t)) (t₀ := t₀) (T := t₀ + (2 * r + 1) / ‖d‖) (r := ρ / 2) (δ := ρ / 2) (b := fun t => B / t₀ - B / t) (b' := fun t => B / t ^ 2) (fun t ht => ?_) (by simp) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (half_pos ρ0) fun t ht => ?_⟩
  · rw [show (fun t => ins V (u t)) = fun t => Φ (sail c.phase.continuous d ζ g t) from funext hu]
    exact (Φ.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (sail_path c.phase gs (by linarith))
  · have tp : 0 < t := t1.trans_le ht
    have := ((hasDerivAt_inv tp.ne').const_mul B).const_sub (B / t₀)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [div_eq_mul_inv])
    field_simp
  · exact fa t (h₁.trans ht)
  · have : 0 ≤ B / t := div_nonneg B0 (t1.trans_le ht).le
    show B / t₀ - B / t ≤ _; linarith
  · have q0 : 0 ≤ (2 * r + 1) / ‖d‖ := by positivity
    have tt : t₀ ≤ t := by linarith
    rw [← (ins V).norm_map, map_sub, hu, hu, ← map_sub, Φ.norm_map]
    have o : ⟪sail c.phase.continuous d ζ g t, sail c.phase.continuous d ζ g t₀⟫_ℂ = 0 := by
      rw [inner_eq]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      show conj (sail c.phase.continuous d ζ g t y) * sail c.phase.continuous d ζ g t₀ y = 0
      rw [sail_at, sail_at, max_eq_left (by linarith : 1 ≤ t), max_eq_left (by linarith : 1 ≤ t₀)]
      unfold ship
      by_cases a : r < ‖low y - t • d‖
      · rw [image_eq_zero_of_notMem_tsupport (hr _ a)]; simp
      · rw [image_eq_zero_of_notMem_tsupport (hr (low y - t₀ • d) ?_)]; · simp
        have q : ‖(t - t₀) • d‖ ≤ ‖low y - t₀ • d‖ + ‖low y - t • d‖ := by
          rw [show (t - t₀) • d = (low y - t₀ • d) - (low y - t • d) by rw [sub_smul]; abel]; exact norm_sub_le _ _
        rw [norm_smul, Real.norm_eq_abs] at q
        have p : (2 * r + 1) / ‖d‖ ≤ t - t₀ := by linarith
        rw [div_le_iff₀ D0] at p
        have := mul_le_mul_of_nonneg_right (le_abs_self (t - t₀)) D0.le
        linarith [not_lt.mp a]
    have q := norm_sub_sq (𝕜 := ℂ) (sail c.phase.continuous d ζ g t) (sail c.phase.continuous d ζ g t₀)
    rw [o] at q
    simp only [map_zero, mul_zero, sub_zero] at q
    nlinarith [norm_nonneg (sail c.phase.continuous d ζ g t - sail c.phase.continuous d ζ g t₀), big t, sq_nonneg ‖sail c.phase.continuous d ζ g t₀‖]

/-- **The constraint nearly holds** in some states of finite length, as nearly as one likes. -/
theorem null (c : Sails a P W S d ζ) (re : Reach c V Φ) {ε : ℝ} (ε0 : 0 < ε) : ∃ x : Dom V, ‖x‖ = 1 ∧ ‖gen V x‖ ≤ ε := by
  obtain ⟨w, ws, N0, sl⟩ := slow d (half_pos ε0)
  obtain ⟨T₁, B₁, T1, B₁0, fa'⟩ := finite c ws
  obtain ⟨u, T₂, B₂, B₂0, hu, Hu⟩ := re w ws
  obtain ⟨T, hT⟩ : ∃ T, T = max T₁ T₂ := ⟨_, rfl⟩
  obtain ⟨B, hB'⟩ : ∃ B, B = B₁ + B₂ := ⟨_, rfl⟩
  have T1 : 1 ≤ T := by rw [hT]; exact T1.trans (le_max_left _ _)
  have B0 : 0 ≤ B := by rw [hB']; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖w‖ * ‖calm ζ 1‖ := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; exact mul_pos N0 (calm_pos ζ)
  have p0 : 0 < ε / 2 * ρ := by positivity
  obtain ⟨t, tT, tB⟩ : ∃ t, T ≤ t ∧ 2 * B / (ε / 2 * ρ) ≤ t := ⟨max T (2 * B / (ε / 2 * ρ)), le_max_left _ _, le_max_right _ _⟩
  have t1 : 1 ≤ t := T1.trans tT
  obtain ⟨N, hN⟩ : ∃ N, N = ‖sail c.phase.continuous d ζ w t‖ := ⟨_, rfl⟩
  have big : ρ ≤ N := by rw [hN, sail_norm, hρ]; exact mul_le_mul_of_nonneg_left (calm_norm ζ t) (norm_nonneg _)
  have N0' : 0 < N := by linarith
  have hB : 2 * (B / t ^ 2) ≤ ε / 2 * N := by
    rw [div_le_iff₀ p0] at tB
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have : ε / 2 * ρ ≤ ε / 2 * N := mul_le_mul_of_nonneg_left big (by linarith)
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ t ^ 2)
    nlinarith [mul_nonneg p0.le (mul_nonneg (by linarith : 0 ≤ t) (by linarith : 0 ≤ t - 1))]
  obtain ⟨f₁, f₂⟩ := fa' t ((le_max_left _ _).trans (hT ▸ tT))
  have f₃ := Hu t ((le_max_right _ _).trans (hT ▸ tT))
  have le₁ : B₁ / t ^ 2 + B₂ / t ^ 2 = B / t ^ 2 := by rw [hB', add_div]
  have p₁ : 0 ≤ B₂ / t ^ 2 := by positivity
  have hd : ‖drift c.phase.continuous d ζ w (ws.of_le one_le_two) t‖ ≤ ε / 2 * N := by
    refine (drift_norm _ _ _ _).trans ?_
    rw [hN, sail_norm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right sl (norm_nonneg _)
  have hn : ‖gen V (u t)‖ ≤ ε * N := by
    have q' := norm_add_le (gen V (u t) - Φ (lawed c ws t)) (Φ (lawed c ws t))
    rw [sub_add_cancel, Φ.norm_map] at q'
    have q := norm_sub_le (drift c.phase.continuous d ζ w (ws.of_le one_le_two) t + ebb c.phase.continuous d ζ w t + Complex.I • lawed c ws t) (drift c.phase.continuous d ζ w (ws.of_le one_le_two) t + ebb c.phase.continuous d ζ w t)
    rw [add_sub_cancel_left, norm_smul, Complex.norm_I, one_mul] at q
    linarith [norm_add_le (drift c.phase.continuous d ζ w (ws.of_le one_le_two) t) (ebb c.phase.continuous d ζ w t)]
  have nx : ‖u t‖ = N := by rw [← (ins V).norm_map, hu, Φ.norm_map, hN]
  refine ⟨((N⁻¹ : ℝ) : ℂ) • u t, ?_, ?_⟩
  · rw [norm_smul, nx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr N0'), inv_mul_cancel₀ N0'.ne']
  · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr N0'), inv_mul_le_iff₀ N0', mul_comm N]
    exact hn

/-- **Time with heavy fields**, for every constraint that carries such a state along. -/
theorem sails [CompleteSpace J] (dense : DenseRange j) (c : Sails a P W S d ζ) (eW : ∀ x, Ŵ x = W (swell a x)) : Emerges j (flux (all a P) Ŵ) := by
  have cW : Continuous Ŵ := by rw [show Ŵ = fun x => W (swell a x) from funext eW]; exact c.cont.comp (swell_cont a)
  refine Founded.emerges dense (fluxed (all_smooth a c.factor) cW) (fluxed_at _ cW) (fluxed_swap (all_even a c.even) _ cW) flux_mirror (fun V e => ?_) fun _ e _ ε0 => null c (reaches c eW e) ε0
  obtain ⟨ψ, -, still⟩ := unchanging e.none e.add e.cont fun _ ε0 => null c (reaches c eW e) ε0
  exact away c (reaches c eW e) (world e.none e.add e.cont still)

#print axioms finite
#print axioms away
#print axioms null
#print axioms sails
end Massive
