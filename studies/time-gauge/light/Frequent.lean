import Waveclocks
import Evenhanded

/- **How common are the clocks?** A state of a universe that never changes has one energy. All states with this energy form a space of `D` dimensions. This page counts the share of them that contain the clocks of `Waveclocks`. The share is given by numbers of states alone: it is close to one if there are nearly as many states with a little less energy. -/
namespace Frequent
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Within Unfolds Matched Stored Waveclocks Evenhanded Unlikely ContinuousLinearMap MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem turn_none : turn 0 = 1 := by simp [turn]

theorem turn_back (x : ℝ) : conj (turn x) = turn (-x) := by
  rw [turn, turn, ← Complex.exp_conj]
  simp

/-- Two hands that turn together at all times have one rate. -/
theorem turn_same {a b : ℝ} (h : ∀ t, turn (a * t) = turn (b * t)) : a = b := by
  by_contra ne
  have d : a - b ≠ 0 := sub_ne_zero.mpr ne
  have e := h (Real.pi / (a - b))
  have : turn (a * (Real.pi / (a - b))) = turn (b * (Real.pi / (a - b))) * turn Real.pi := by
    rw [← turn_add]
    congr 1
    field_simp
    ring
  rw [e] at this
  have p : turn Real.pi = -1 := by rw [turn, Complex.exp_pi_mul_I]
  rw [p, mul_neg_one] at this
  have z : turn (b * (Real.pi / (a - b))) = 0 := by linear_combination (1 / 2 : ℂ) * this
  have n := turn_norm (b * (Real.pi / (a - b)))
  rw [z, norm_zero] at n
  exact zero_ne_one n

/-- **The states with the energy `E`.** The law does nothing to them but multiply them by a number of size one. -/
def shell (U : ℝ → V ≃ₗᵢ[ℂ] V) (E : ℝ) : Submodule ℂ V where
  carrier := {v | ∀ t, U t v = turn (-E * t) • v}
  zero_mem' t := by rw [map_zero, smul_zero]
  add_mem' hv hw t := by rw [map_add, hv t, hw t, smul_add]
  smul_mem' c v hv t := by rw [map_smul, hv t, smul_comm]

theorem shell_closed (U : ℝ → V ≃ₗᵢ[ℂ] V) (E : ℝ) : IsClosed (shell U E : Set V) := by
  have : (shell U E : Set V) = ⋂ t, {v | U t v = turn (-E * t) • v} := by ext v; simp [shell]
  rw [this]
  exact isClosed_iInter fun t => isClosed_eq (U t).continuous (continuous_const_smul _)

variable [CompleteSpace V] {U : ℝ → V ≃ₗᵢ[ℂ] V} {E ω : ℝ} {c : V →L[ℂ] V}

instance : CompleteSpace (shell U E) := (shell_closed U E).completeSpace_coe

omit [CompleteSpace V] in
/-- A hand that the law turns at the rate `ω` takes every state with one energy to a state with one energy. -/
theorem down (ticks : ∀ t v, c (U t v) = turn (ω * t) • U t (c v)) {v : V} (hv : v ∈ shell U E) : c v ∈ shell U (E + ω) := fun t => by
  have h := ticks t v
  rw [hv t, map_smul] at h
  have e : turn (-(ω * t)) • turn (ω * t) • U t (c v) = U t (c v) := by rw [smul_smul, ← turn_add, add_neg_cancel, turn_none, one_smul]
  rw [← e, ← h, smul_smul, ← turn_add]
  congr 2
  ring

/-- Its adjoint takes it back. -/
theorem up (ticks : ∀ t v, c (U t v) = turn (ω * t) • U t (c v)) {v : V} (hv : v ∈ shell U (E + ω)) : adjoint c v ∈ shell U E := fun t => by
  refine ext_inner_right ℂ fun w => ?_
  obtain ⟨u, rfl⟩ := (U t).surjective w
  have h := ticks t u
  have hv' : ⟪v, U t (c u)⟫_ℂ = conj (turn (-(E + ω) * -t)) * ⟪v, c u⟫_ℂ := by
    have := (U t).inner_map_map v (c u)
    rw [hv t, inner_smul_left] at this
    rw [← this, ← mul_assoc, ← map_mul, ← turn_add]
    rw [show -(E + ω) * t + -(E + ω) * -t = 0 by ring, turn_none, map_one, one_mul]
  rw [(U t).inner_map_map, adjoint_inner_left, inner_smul_left, adjoint_inner_left, h, inner_smul_right, hv', ← mul_assoc, ← mul_assoc]
  have : conj (turn (-E * t)) * turn (ω * t) * conj (turn (-(E + ω) * -t)) = 1 := by
    rw [turn_back, turn_back, ← turn_add, ← turn_add, ← turn_none]
    congr 1
    ring
  rw [this, one_mul]

section count
variable [FiniteDimensional ℂ (shell U E)] {ι : Type*} [Fintype ι]

/-- **The sum rule.** Take a hand that can always be turned back, and any basis of the states with the energy `E`. The chances that the hand finds something, added up over the basis, give the number of independent states with the energy to which it leads. -/
theorem count (full : c * adjoint c = 1) (ticks : ∀ t v, c (U t v) = turn (ω * t) • U t (c v)) (u : OrthonormalBasis ι ℂ (shell U E)) : ∑ i, ‖c (u i)‖ ^ 2 = Module.finrank ℂ (shell U (E + ω)) := by
  have iso : ∀ v, ‖adjoint c v‖ = ‖v‖ := fun v => by
    have : ⟪adjoint c v, adjoint c v⟫_ℂ = ⟪v, v⟫_ℂ := by rw [adjoint_inner_left, ← ContinuousLinearMap.mul_apply, full, ContinuousLinearMap.one_apply]
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ V, this]
  let g : shell U (E + ω) →ₗ[ℂ] shell U E := (adjoint c).toLinearMap.restrict fun v hv => up ticks hv
  have gi : Function.Injective g := fun v w h => by
    have h' : adjoint c (v - w : V) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    have : ‖(v - w : V)‖ = 0 := by rw [← iso, h', norm_zero]
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp this))
  haveI : FiniteDimensional ℂ (shell U (E + ω)) := FiniteDimensional.of_injective g gi
  let w := stdOrthonormalBasis ℂ (shell U (E + ω))
  have a : ∀ i, ‖c (u i)‖ ^ 2 = ∑ j, ‖⟪(u i : V), adjoint c (w j)⟫_ℂ‖ ^ 2 := fun i => by
    have := w.sum_sq_norm_inner_right ⟨c (u i), down ticks (u i).2⟩
    rw [Submodule.coe_norm] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [adjoint_inner_right, ← norm_inner_symm]
    rfl
  have b : ∀ j, ∑ i, ‖⟪(u i : V), adjoint c (w j)⟫_ℂ‖ ^ 2 = 1 := fun j => by
    have := u.sum_sq_norm_inner_right ⟨adjoint c (w j), up ticks (w j).2⟩
    rw [Submodule.coe_norm, iso] at this
    have n : ‖((w j : shell U (E + ω)) : V)‖ = 1 := w.orthonormal.1 j
    rw [n, one_pow] at this
    exact this
  rw [Finset.sum_congr rfl fun i _ => a i, Finset.sum_comm, Finset.sum_congr rfl fun j _ => b j]
  simp

end count

section all
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (H) in
/-- Nothing moves. All unitary maps of `H` commute with this. -/
def calm : ℝ → H →ₗᵢ[ℂ] H := fun _ => LinearIsometry.id

variable [FiniteDimensional ℂ H]

/-- The average over all unitary maps prefers no side. -/
theorem even_right (go : ℝ → H →ₗᵢ[ℂ] H) (h : changes go) : (even go).map (· * h) = even go := by
  haveI : IsProbabilityMeasure ((even go).map (· * h)) := Measure.isProbabilityMeasure_map (continuous_mul_right h).aemeasurable
  haveI : ((even go).map (· * h)).IsMulLeftInvariant := ⟨fun g => by
    rw [Measure.map_map (continuous_mul_left g).measurable (continuous_mul_right h).measurable]
    have : (g * ·) ∘ (· * h) = (· * h) ∘ (g * ·) := funext fun x => (mul_assoc g x h).symm
    rw [this, ← Measure.map_map (continuous_mul_right h).measurable (continuous_mul_left g).measurable, map_mul_left_eq_self]⟩
  exact only_even go _

/-- **The share of the states of length one for which `P` holds.** Take one state `Ψ` and turn it by all unitary maps, with the average that prefers none of them. By `share_any` it does not matter with which state one starts. -/
noncomputable def share (Ψ : H) (P : H → Prop) : ℝ := (even (calm H)).real {g | P (act (calm H) g Ψ)}

omit [FiniteDimensional ℂ H] in
theorem onto {Ψ Φ : H} (one : ‖Ψ‖ = 1) (one' : ‖Φ‖ = 1) : ∃ g, act (calm H) g Ψ = Φ := by
  obtain ⟨W, _, h⟩ := reach (go := calm H) one' one fun t => ⟨1, (one_smul ℂ Φ).symm, (one_smul ℂ Ψ).symm⟩
  obtain ⟨g, hg⟩ := all (calm H) W fun _ _ => rfl
  exact ⟨g, by rw [hg, h]⟩

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
/-- An average over a group that prefers no side from the right gives a set and its right translate the same share. -/
theorem shifted {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G} {h : G} (e : μ.map (· * h) = μ) (s : Set G) : μ.real {g | g * h ∈ s} = μ.real s := by
  have m := (MeasurableEquiv.mulRight h).map_apply (μ := μ) s
  rw [MeasurableEquiv.coe_mulRight, e] at m
  rw [Measure.real, Measure.real, m]
  rfl

theorem share_any {Ψ Φ : H} (one : ‖Ψ‖ = 1) (one' : ‖Φ‖ = 1) (P : H → Prop) : share Ψ P = share Φ P := by
  obtain ⟨h, rfl⟩ := onto one one'
  rw [share, share, ← shifted (even_right (calm H) h)]
  simp only [Set.mem_setOf_eq, map_mul]
  rfl

omit [FiniteDimensional ℂ H] in
theorem act_smooth (v : H) : Continuous fun g : changes (calm H) => act (calm H) g v := by
  have : (fun g : changes (calm H) => act (calm H) g v) = fun g => (g.1.1 : H →L[ℂ] H) v := funext fun g => act_apply (calm H) g v
  rw [this]
  exact (ContinuousLinearMap.apply ℂ H v).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)

/-- **The average over all states of length one.** Let `q` be a bounded continuous amount that adds up to `s` over every basis. Then its average over all states of length one is `s` divided by the number of dimensions. -/
theorem average {ι : Type*} [Fintype ι] [Nonempty ι] {q : H → ℝ} (cont : Continuous q) {C : ℝ} (bound : ∀ v, ‖v‖ = 1 → |q v| ≤ C) {s : ℝ} (sum : ∀ u : OrthonormalBasis ι ℂ H, ∑ i, q (u i) = s) (u : OrthonormalBasis ι ℂ H) {Ψ : H} (one : ‖Ψ‖ = 1) :
    ∫ g, q (act (calm H) g Ψ) ∂(even (calm H)) = s / Fintype.card ι := by
  have ones : ∀ i, ‖u i‖ = 1 := u.orthonormal.1
  have co : ∀ v : H, Continuous fun g : changes (calm H) => q (act (calm H) g v) := fun v => cont.comp (act_smooth v)
  have int : ∀ v : H, ‖v‖ = 1 → Integrable (fun g : changes (calm H) => q (act (calm H) g v)) (even (calm H)) := fun v hv =>
    Integrable.of_bound (co v).measurable.aestronglyMeasurable C (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs]
      exact bound _ (by rw [LinearIsometryEquiv.norm_map, hv]))
  have each : ∀ i, ∫ g, q (act (calm H) g (u i)) ∂(even (calm H)) = ∫ g, q (act (calm H) g Ψ) ∂(even (calm H)) := fun i => by
    obtain ⟨h, hh⟩ := onto one (ones i)
    conv_rhs => rw [← even_right (calm H) h]
    rw [integral_map (continuous_mul_right h).aemeasurable (co Ψ).measurable.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show q _ = q _
    rw [map_mul, ← hh]
    rfl
  have tot : ∑ i, ∫ g, q (act (calm H) g (u i)) ∂(even (calm H)) = s := by
    rw [← integral_finset_sum _ fun i _ => int _ (ones i)]
    have : ∀ g, ∑ i, q (act (calm H) g (u i)) = s := fun g => by
      have := sum (u.map (act (calm H) g))
      simpa using this
    simp [this]
  rw [Finset.sum_congr rfl fun i _ => each i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at tot
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  linarith

end all

section rare
variable [FiniteDimensional ℂ (shell U E)]

/-- The number of independent states with the energy `E`. -/
noncomputable def states (U : ℝ → V ≃ₗᵢ[ℂ] V) (E : ℝ) : ℝ := Module.finrank ℂ (shell U E)

/-- **How often a hand finds something, on average over all states that never change.** Take all states of length one with the energy `E`. The average chance that the hand finds something is the number of states with the energy to which the hand leads, divided by the number of states with the energy `E`. -/
theorem mean (small : ‖c‖ ≤ 1) (full : c * adjoint c = 1) (ticks : ∀ t v, c (U t v) = turn (ω * t) • U t (c v)) {Ψ : shell U E} (one : ‖Ψ‖ = 1) :
    ∫ g, ‖c (act (calm (shell U E)) g Ψ : shell U E)‖ ^ 2 ∂(even (calm (shell U E))) = states U (E + ω) / states U E := by
  have n0 : Ψ ≠ 0 := by rintro rfl; simp at one
  haveI : Nontrivial (shell U E) := ⟨Ψ, 0, n0⟩
  haveI : Nonempty (Fin (Module.finrank ℂ (shell U E))) := ⟨⟨0, Module.finrank_pos⟩⟩
  have := average (q := fun v : shell U E => ‖c v‖ ^ 2) (C := 1) (by fun_prop) (fun v hv => ?_) (s := states U (E + ω)) (fun u => count full ticks u) (stdOrthonormalBasis ℂ (shell U E)) one
  · rw [this, Fintype.card_fin, states, states]
  · have hv' : ‖(v : V)‖ = 1 := hv
    rw [abs_of_nonneg (by positivity)]
    refine pow_le_one₀ (norm_nonneg _) ((c.le_opNorm _).trans ?_)
    rw [hv', mul_one]
    exact small

/-- There are at least as many states with the energy `E` as with the energy to which the hand leads. -/
theorem more (full : c * adjoint c = 1) (ticks : ∀ t v, c (U t v) = turn (ω * t) • U t (c v)) (small : ‖c‖ ≤ 1) : states U (E + ω) ≤ states U E := by
  let u := stdOrthonormalBasis ℂ (shell U E)
  rw [states, ← count full ticks u, states]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_eq (by simp)
  refine pow_le_one₀ (norm_nonneg _) ((c.le_opNorm _).trans ?_)
  have : ‖((u i : shell U E) : V)‖ = 1 := u.orthonormal.1 i
  rw [this, mul_one]
  exact small

/-- **Nearly all.** The share of the unchanging states in which the hand finds nothing with a chance of more than `y`. -/
theorem nearly (small : ‖c‖ ≤ 1) (full : c * adjoint c = 1) (ticks : ∀ t v, c (U t v) = turn (ω * t) • U t (c v)) {Ψ : shell U E} (one : ‖Ψ‖ = 1) {y : ℝ} (y0 : 0 < y) :
    share Ψ (fun v => ‖c v‖ ^ 2 < 1 - y) ≤ (1 - states U (E + ω) / states U E) / y := by
  have le1 : ∀ v : shell U E, ‖v‖ = 1 → ‖c v‖ ^ 2 ≤ 1 := fun v hv => by
    have hv' : ‖(v : V)‖ = 1 := hv
    refine pow_le_one₀ (norm_nonneg _) ((c.le_opNorm _).trans ?_)
    rw [hv', mul_one]
    exact small
  have on : ∀ g, ‖act (calm (shell U E)) g Ψ‖ = 1 := fun g => by rw [LinearIsometryEquiv.norm_map, one]
  have co : Continuous fun g : changes (calm (shell U E)) => ‖c (act (calm (shell U E)) g Ψ : shell U E)‖ ^ 2 := (c.continuous.comp (continuous_subtype_val.comp (act_smooth Ψ))).norm.pow 2
  have int : Integrable (fun g : changes (calm (shell U E)) => ‖c (act (calm (shell U E)) g Ψ : shell U E)‖ ^ 2) (even (calm (shell U E))) :=
    Integrable.of_bound co.measurable.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact le1 _ (on g))
  have m := mul_meas_ge_le_integral_of_nonneg (μ := even (calm (shell U E))) (f := fun g => 1 - ‖c (act (calm (shell U E)) g Ψ : shell U E)‖ ^ 2) (Filter.Eventually.of_forall fun g => sub_nonneg.mpr (le1 _ (on g))) ((integrable_const _).sub int) y
  rw [integral_sub (integrable_const _) int, mean small full ticks one] at m
  simp only [integral_const, measureReal_univ_eq_one, smul_eq_mul, mul_one] at m
  rw [le_div_iff₀ y0, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun g hg => ?_) y0.le) m
  rw [Set.mem_setOf_eq] at hg ⊢
  linarith

/-- The same for anything that follows if the hand finds something nearly always. -/
theorem nearly_all (small : ‖c‖ ≤ 1) (full : c * adjoint c = 1) (ticks : ∀ t v, c (U t v) = turn (ω * t) • U t (c v)) {Ψ : shell U E} (one : ‖Ψ‖ = 1) {y : ℝ} (y0 : 0 < y) {P : V → Prop} (good : ∀ v ∈ shell U E, ‖v‖ = 1 → 1 - y ≤ ‖c v‖ ^ 2 → P v) :
    share Ψ (fun v => ¬ P v) ≤ (1 - states U (E + ω) / states U E) / y := by
  refine le_trans (measureReal_mono fun g hg => ?_) (nearly small full ticks one y0)
  rw [Set.mem_setOf_eq] at hg ⊢
  by_contra hh
  push_neg at hh
  have n : ‖act (calm (shell U E)) g Ψ‖ = 1 := by rw [LinearIsometryEquiv.norm_map, one]
  exact hg (good _ (act (calm (shell U E)) g Ψ).2 n hh)

end rare
section many
/-- **If there is a clock, it is found at most energies.** Go up in steps of the energy that the hand takes out. At each step compare the number of states before and after it. The losses `1 - before / after` of all steps together are at most the logarithm of the number of states at the end, which is the entropy. So if the entropy grows more slowly than the energy, the loss is small at nearly all steps. -/
theorem most {e : ℕ → ℝ} (step : ∀ m, e (m + 1) + ω = e m) (dim : ∀ m, FiniteDimensional ℂ (shell U (e m))) (small : ‖c‖ ≤ 1) (full : c * adjoint c = 1) (ticks : ∀ t v, c (U t v) = turn (ω * t) • U t (c v)) (first : 1 ≤ states U (e 0)) (N : ℕ) :
    ∑ m ∈ Finset.range N, (1 - states U (e m) / states U (e (m + 1))) ≤ Real.log (states U (e N)) := by
  have up : ∀ m, states U (e m) ≤ states U (e (m + 1)) := fun m => by
    haveI := dim (m + 1)
    have := more (E := e (m + 1)) full ticks small
    rwa [step] at this
  have pos : ∀ m, 1 ≤ states U (e m) := fun m => by
    induction m with
    | zero => exact first
    | succ m ih => exact ih.trans (up m)
  induction N with
  | zero => simpa using Real.log_nonneg first
  | succ N ih =>
    have a := lt_of_lt_of_le one_pos (pos N)
    have b := lt_of_lt_of_le one_pos (pos (N + 1))
    have l := Real.one_sub_inv_le_log_of_pos (div_pos b a)
    rw [inv_div, Real.log_div b.ne' a.ne'] at l
    rw [Finset.sum_range_succ]
    linarith

end many

section field
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {w : κ → ℝ}

omit [Countable κ] in
theorem energy_many (w : κ → ℝ) (r : κ →₀ ℕ) (m : ℕ) : energy w (m • r) = m * energy w r := by
  induction m with
  | zero => rw [zero_smul, Nat.cast_zero, zero_mul]; exact Finsupp.sum_zero_index
  | succ m ih => rw [succ_nsmul, energy_add, ih]; push_cast; ring

theorem swap_none (q : κ →₀ ℕ) : swap (W := W) 0 q = take q := by
  have z : take (W := W) (0 : κ →₀ ℕ) = 1 := ContinuousLinearMap.ext fun f => same fun n => by rw [take_at, add_zero]; rfl
  rw [swap, z, ← star_eq_adjoint, star_one, one_mul]

/-- To take quanta out of the field is a hand, and it can always be turned back. -/
theorem take_ticks (R : ℝ → W ≃ₗᵢ[ℂ] W) (q : κ →₀ ℕ) (t : ℝ) (f : Field κ W) : take q (law w R t f) = turn (-energy w q * t) • law w R t (take q f) := by
  have := swap_ticks (ω := w) (R := R) 0 q t f
  rwa [swap_none, show energy w 0 = 0 from Finsupp.sum_zero_index, zero_sub] at this

/-- **Clocks are common.** The universe is a field in a box and any rest with any law. Take two exchanges of quanta that are the hands of two clocks with one rate, as in `Waveclocks.clocks`. Look at all states of length one with the energy `E`. None of them ever changes. The share of them that are not mixtures of histories with `K` moments, up to `x`, is at most `(1 - r) / x ^ 4`. Here `r` is the number of independent states with the energy `E` less the energy that the comparison takes out of two of the waves, divided by the number of states with the energy `E`. So nearly every unchanging state contains the clocks, if there are nearly as many states with a little less energy. -/
theorem common {T : ℝ} [Fact (0 < T)] (R : ℝ → W ≃ₗᵢ[ℂ] W) {p q p' q' : κ →₀ ℕ} (h : Apart p q p' q') (same : energy w p - energy w q = energy w p' - energy w q') (runs : energy w p - energy w q ≠ 0)
    [FiniteDimensional ℂ (shell (law (W := W) w R) E)] {Ψ : shell (law (W := W) w R) E} (one : ‖Ψ‖ = 1) (round : ∃ m : ℤ, (energy w p - energy w q) * T = 2 * Real.pi * m) {K L : ℕ} (hK : K ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1 / 4) (many : 5 * K ^ 2 / x ^ 3 ≤ L) :
    share Ψ (fun v => ¬ Mixture (law (W := W) w R) (swap p q) (swap p' q') T (energy w p - energy w q) v K L x) ≤ (1 - states (law (W := W) w R) (E - (L + K) * energy w (p + q')) / states (law (W := W) w R) E) / x ^ 4 := by
  have n := nearly_all (c := take (W := W) ((L + K) • (p + q'))) (ω := -energy w ((L + K) • (p + q'))) (lower_small _) (lower_full _) (take_ticks R _) one (pow_pos x0 4) (P := fun v => Mixture (law (W := W) w R) (swap p q) (swap p' q') T (energy w p - energy w q) v K L x) fun v hv v1 hh =>
    (Waveclocks.clocks R h same runs).histories v1 (fun t => ⟨_, hv t⟩) round hK x0 x1 many (by rw [enough h, ← swap_norm 0, swap_none]; exact hh)
  rwa [energy_many, ← sub_eq_add_neg, Nat.cast_add] at n

end field

#print axioms turn_none
#print axioms turn_back
#print axioms turn_same
#print axioms shell_closed
#print axioms down
#print axioms up
#print axioms count
#print axioms even_right
#print axioms onto
#print axioms shifted
#print axioms share_any
#print axioms act_smooth
#print axioms average
#print axioms mean
#print axioms more
#print axioms nearly
#print axioms nearly_all
#print axioms most
#print axioms energy_many
#print axioms swap_none
#print axioms take_ticks
#print axioms common
end Frequent
