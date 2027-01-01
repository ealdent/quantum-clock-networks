import Always

/- Relativity has more than one constraint, and a clock can be moved in more than one direction. Let two symmetries `V` and `W` of the universe commute, and let them move one yes/no question to the questions `E s t`.
   Along every route through the readings there is the rule of `Always`. Do two routes with the same ends give the same comparison of the rest? -/
namespace Routes
open Carried Lawful Averaged Always NormedSpace
open scoped InnerProductSpace

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S] {h k : S →L[ℂ] S}

section laws

theorem short (skew : ∀ u v, ⟪h u, v⟫_ℂ = -⟪u, h v⟫_ℂ) (t : ℝ) : ‖exp ℝ (t • h)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by rw [flow_norm skew, one_mul]

/-- How far a law is from commuting with a map `T`. -/
theorem drift (skew : ∀ u v, ⟪h u, v⟫_ℂ = -⟪u, h v⟫_ℂ) (T : S →L[ℂ] S) (s : ℝ) : ‖T * exp ℝ (s • h) - exp ℝ (s • h) * T‖ ≤ ‖T * h - h * T‖ * |s| := by
  let f : ℝ → S →L[ℂ] S := fun r => exp ℝ ((s - r) • h) * (T * exp ℝ (r • h))
  let f' : ℝ → S →L[ℂ] S := fun r => exp ℝ ((s - r) • h) * ((T * h - h * T) * exp ℝ (r • h))
  have d : ∀ r, HasDerivAt f (f' r) r := fun r => by
    have a : HasDerivAt (fun r : ℝ => exp ℝ (r • h)) (h * exp ℝ (r • h)) r := hasDerivAt_exp_smul_const' h r
    have b : HasDerivAt (fun r : ℝ => exp ℝ ((s - r) • h)) (-(exp ℝ ((s - r) • h) * h)) r := (hasDerivAt_exp_smul_const h (s - r)).comp_const_sub s r
    refine (b.mul (a.const_mul T)).congr_deriv ?_
    simp only [f']; noncomm_ring
  have bound : ∀ r, ‖f' r‖ ≤ ‖T * h - h * T‖ := fun r => by
    calc ‖f' r‖ ≤ ‖exp ℝ ((s - r) • h)‖ * (‖T * h - h * T‖ * ‖exp ℝ (r • h)‖) := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖T * h - h * T‖ * 1) := by gcongr <;> exact short skew _
      _ = _ := by ring
  have := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (fun r _ => (d r).hasDerivWithinAt) (fun r _ => bound r) (Set.mem_univ 0) (Set.mem_univ s)
  simpa [f] using this

/-- **Two laws, one after the other, in both orders.** The difference is at most the area `|s| |t|` times the size of the commutator of the energies. -/
theorem area (sh : ∀ u v, ⟪h u, v⟫_ℂ = -⟪u, h v⟫_ℂ) (sk : ∀ u v, ⟪k u, v⟫_ℂ = -⟪u, k v⟫_ℂ) (s t : ℝ) :
    ‖exp ℝ (s • h) * exp ℝ (t • k) - exp ℝ (t • k) * exp ℝ (s • h)‖ ≤ ‖h * k - k * h‖ * |s| * |t| := by
  refine (drift sk (exp ℝ (s • h)) t).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg t))
  have := drift sh k s
  rwa [norm_sub_rev, norm_sub_rev (k * h)] at this

end laws

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {E : ℝ → ℝ → J →ₗ[ℂ] J} {V W : ℝ → J →ₗᵢ[ℂ] J} {c : S →ₗᵢ[ℂ] J} {K L : S → J}

/-- One question and two commuting symmetries. `K u` and `L u` are the rates at which they change the state `u` of the rest at the reading `(0, 0)`, and `h u` and `k u` are what the question lets through of these. -/
structure Two (E : ℝ → ℝ → J →ₗ[ℂ] J) (V W : ℝ → J →ₗᵢ[ℂ] J) (c : S →ₗᵢ[ℂ] J) (K L : S → J) (h k : S →L[ℂ] S) : Prop where
  asks : ∀ s, Asks (E s)
  first : ∀ t, Moves (fun s => E s t) V
  second : ∀ s, Moves (E s) W
  both : ∀ s t x, V s (W t x) = W t (V s x)
  yes : ∀ u, E 0 0 (c u) = c u
  onto : ∀ x, E 0 0 x = x → ∃ u, c u = x
  rateV : ∀ u, HasDerivAt (fun s => V s (c u)) (K u) 0
  rateW : ∀ u, HasDerivAt (fun t => W t (c u)) (L u) 0
  meanV : ∀ u, E 0 0 (K u) = c (h u)
  meanW : ∀ u, E 0 0 (L u) = c (k u)

variable (T : Two E V W c K L h k)
include T

omit [CompleteSpace S] in
theorem Two.skewV : ∀ u v, ⟪h u, v⟫_ℂ = -⟪u, h v⟫_ℂ := fun u v => by
  have a := (T.rateV u).inner ℂ (T.rateV v)
  simp only [LinearIsometry.inner_map_map, (T.first 0).none] at a
  have b := a.unique (hasDerivAt_const (0 : ℝ) ⟪u, v⟫_ℂ)
  have e₁ : ⟪h u, v⟫_ℂ = ⟪K u, c v⟫_ℂ := by rw [← c.inner_map_map, ← T.meanV, (T.asks 0).both, T.yes]
  have e₂ : ⟪u, h v⟫_ℂ = ⟪c u, K v⟫_ℂ := by rw [← c.inner_map_map, ← T.meanV, ← (T.asks 0).both, T.yes]
  rw [e₁, e₂]; exact eq_neg_of_add_eq_zero_right b

omit [CompleteSpace S] in
theorem Two.skewW : ∀ u v, ⟪k u, v⟫_ℂ = -⟪u, k v⟫_ℂ := fun u v => by
  have a := (T.rateW u).inner ℂ (T.rateW v)
  simp only [LinearIsometry.inner_map_map, (T.second 0).none] at a
  have b := a.unique (hasDerivAt_const (0 : ℝ) ⟪u, v⟫_ℂ)
  have e₁ : ⟪k u, v⟫_ℂ = ⟪L u, c v⟫_ℂ := by rw [← c.inner_map_map, ← T.meanW, (T.asks 0).both, T.yes]
  have e₂ : ⟪u, k v⟫_ℂ = ⟪c u, L v⟫_ℂ := by rw [← c.inner_map_map, ← T.meanW, ← (T.asks 0).both, T.yes]
  rw [e₁, e₂]; exact eq_neg_of_add_eq_zero_right b

omit T in
/-- The state `u` of the rest at the reading `(s, t)`, compared along the route that goes first in the direction of `V` and then in the direction of `W`. -/
noncomputable def left (V W : ℝ → J →ₗᵢ[ℂ] J) (c : S →ₗᵢ[ℂ] J) (h k : S →L[ℂ] S) (s t : ℝ) (u : S) : J := V s (W t (c (exp ℝ (-t • k) (exp ℝ (-s • h) u))))

omit T in
/-- The same along the route that goes first in the direction of `W`. -/
noncomputable def right (V W : ℝ → J →ₗᵢ[ℂ] J) (c : S →ₗᵢ[ℂ] J) (h k : S →L[ℂ] S) (s t : ℝ) (u : S) : J := V s (W t (c (exp ℝ (-s • h) (exp ℝ (-t • k) u))))

/-- **The rule along a route with a corner.** From the reading `(s, 0)` on, `left` is the one rule that the questions `E s t` supply. It starts where the first part of the route ended. -/
theorem leg (cont : ∀ z, Continuous fun t => W t z) (s : ℝ) : ∃ P : ℝ → S →ₗᵢ[ℂ] J, Rule (E s) Set.univ P ∧ ∀ t u, P t u = left V W c h k s t u := by
  have fw : ∀ x, V s (V (-s) x) = x := fun x => by rw [← (T.first 0).add, add_neg_cancel, (T.first 0).none]
  have bw : ∀ u, exp ℝ (-s • h) (exp ℝ (s • h) u) = u := fun u => by rw [← flow_add, neg_add_cancel, zero_smul, exp_zero]; rfl
  have wb : ∀ u, exp ℝ (s • h) (exp ℝ (-s • h) u) = u := fun u => by rw [← flow_add, add_neg_cancel, zero_smul, exp_zero]; rfl
  let c' : S →ₗᵢ[ℂ] J := (V s).comp (c.comp (evolve T.skewV (-s)))
  have hc' : ∀ u, c' u = V s (c (exp ℝ (-s • h) u)) := fun _ => rfl
  have sh : ∀ x, E s 0 (V s x) = V s (E 0 0 x) := fun x => by have := (T.first 0).shift s 0 x; rw [zero_add] at this; exact this.symm
  let w : ℝ → S →ₗᵢ[ℂ] S := fun t => (evolve T.skewV s).comp ((evolve T.skewW t).comp (evolve T.skewV (-s)))
  have hw : ∀ t u, w t u = exp ℝ (s • h) (exp ℝ (t • k) (exp ℝ (-s • h) u)) := fun _ _ => rfl
  have e : Energy (E s) W c' Set.univ (fun u => V s (L (exp ℝ (-s • h) u))) (fun u => exp ℝ (s • h) (k (exp ℝ (-s • h) u))) w :=
    { dense := dense_univ
      yes := fun u => by rw [hc', sh, T.yes]
      onto := fun x hx => by
        obtain ⟨u, hu⟩ := T.onto (V (-s) x) (by
          have := (T.first 0).shift (-s) s x
          rw [add_neg_cancel, hx] at this; exact this.symm)
        exact ⟨exp ℝ (s • h) u, by rw [hc', bw, hu, fw]⟩
      whole := fun u _ => by
        have := ((V s).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (T.rateW (exp ℝ (-s • h) u))
        refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
        exact (T.both s t _).symm
      mean := fun u _ => by rw [sh, T.meanW, hc', bw]
      rest := fun u _ => by
        have := (((exp ℝ (s • h) : S →L[ℂ] S).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt 0 (flow k (exp ℝ (-s • h) u) 0)
        simpa only [zero_smul, exp_zero] using this
      stays := fun _ _ _ => Set.mem_univ _
      none := fun u => by rw [hw, zero_smul, exp_zero]; exact wb u
      add := fun a b u => by rw [hw, hw, hw, bw, flow_add] }
  refine ⟨_, rule (T.second s) cont e, fun t u => ?_⟩
  simp only [LinearIsometry.coe_comp, Function.comp_apply]
  rw [hw, hc', bw, left, T.both]

omit T in
/-- **When do all routes agree?** If and only if the two averaged energies commute. -/
theorem agree : (∀ s t u, left V W c h k s t u = right V W c h k s t u) ↔ h * k = k * h := by
  constructor
  · intro a
    have b : ∀ s t : ℝ, ∀ u, exp ℝ (t • k) (exp ℝ (s • h) u) = exp ℝ (s • h) (exp ℝ (t • k) u) := fun s t u => by
      have := c.injective ((W _).injective ((V _).injective (a (-s) (-t) u)))
      rwa [neg_neg, neg_neg] at this
    have d : ∀ s : ℝ, ∀ u, k (exp ℝ (s • h) u) = exp ℝ (s • h) (k u) := fun s u => by
      have l := flow k (exp ℝ (s • h) u) 0
      have r := (((exp ℝ (s • h) : S →L[ℂ] S).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt 0 (flow k u 0)
      simp only [zero_smul, exp_zero, ContinuousLinearMap.one_apply] at l r
      exact l.unique (r.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => b s t u))
    ext u
    have l := ((k.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt 0 (flow h u 0)
    have r := flow h (k u) 0
    simp only [zero_smul, exp_zero, ContinuousLinearMap.one_apply] at l r
    exact r.unique (l.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (d s u).symm))
  · intro a s t u
    have e : exp ℝ (-t • k) * exp ℝ (-s • h) = exp ℝ (-s • h) * exp ℝ (-t • k) := by
      have : Commute (-t • k) (-s • h) := ((show Commute k h from a.symm).smul_left _).smul_right _
      exact this.exp ℝ
    unfold left right
    rw [show exp ℝ (-t • k) (exp ℝ (-s • h) u) = (exp ℝ (-t • k) * exp ℝ (-s • h)) u from rfl, e]; rfl

/-- **How far can two routes be apart?** At most the area between them times the size of the commutator, which is called the curvature here. -/
theorem apart (s t : ℝ) (u : S) : ‖left V W c h k s t u - right V W c h k s t u‖ ≤ ‖h * k - k * h‖ * |s| * |t| * ‖u‖ := by
  have := area T.skewV T.skewW (-s) (-t)
  unfold left right
  rw [← map_sub, ← map_sub, ← map_sub, (V s).norm_map, (W t).norm_map, c.norm_map, norm_sub_rev]
  refine (ContinuousLinearMap.le_opNorm (exp ℝ (-s • h) * exp ℝ (-t • k) - exp ℝ (-t • k) * exp ℝ (-s • h)) u).trans ?_
  rw [abs_neg, abs_neg] at this
  exact mul_le_mul_of_nonneg_right this (norm_nonneg u)

omit [CompleteSpace S] in
theorem swap (u v : S) : ⟪K u, L v⟫_ℂ = ⟪L u, K v⟫_ℂ := by
  have iV : ∀ s x y, ⟪V s x, y⟫_ℂ = ⟪x, V (-s) y⟫_ℂ := fun s x y => by
    rw [← (V s).inner_map_map x, ← (T.first 0).add, add_neg_cancel, (T.first 0).none]
  have iW : ∀ s x y, ⟪x, W s y⟫_ℂ = ⟪W (-s) x, y⟫_ℂ := fun s x y => by
    rw [← (W s).inner_map_map (W (-s) x), ← (T.second 0).add, add_neg_cancel, (T.second 0).none]
  have neg : ∀ {g : ℝ → J} {g' : J}, HasDerivAt g g' 0 → HasDerivAt (fun s => g (-s)) (-g') 0 := fun {g g'} hg => by
    have := (show HasDerivAt g g' (-0) by rwa [neg_zero]).scomp (0 : ℝ) (hasDerivAt_neg 0)
    rwa [neg_one_smul] at this
  have eq : ∀ s t, ⟪V s (c u), W t (c v)⟫_ℂ = ⟪W (-t) (c u), V (-s) (c v)⟫_ℂ := fun s t => by rw [iV, T.both, iW]
  have one : ∀ t, ⟪K u, W t (c v)⟫_ℂ = ⟪W (-t) (c u), -K v⟫_ℂ := fun t => by
    have a := (T.rateV u).inner ℂ (hasDerivAt_const (0 : ℝ) (W t (c v)))
    have b := (hasDerivAt_const (0 : ℝ) (W (-t) (c u))).inner ℂ (neg (T.rateV v))
    rw [inner_zero_right, zero_add] at a
    rw [inner_zero_left, add_zero] at b
    exact a.unique (b.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => eq s t))
  have a := (hasDerivAt_const (0 : ℝ) (K u)).inner ℂ (T.rateW v)
  have b := (neg (T.rateW u)).inner ℂ (hasDerivAt_const (0 : ℝ) (-K v))
  rw [inner_zero_left, add_zero] at a
  rw [inner_zero_right, zero_add, inner_neg_neg] at b
  exact a.unique (b.congr_of_eventuallyEq (Filter.Eventually.of_forall one))

omit [CompleteSpace S] in
/-- **Where the curvature comes from.** Only from the parts of the two changes in which the clock no longer shows the reading. -/
theorem curve (u v : S) : ⟪u, (h * k - k * h) v⟫_ℂ = ⟪K u - c (h u), L v - c (k v)⟫_ℂ - ⟪L u - c (k u), K v - c (h v)⟫_ℂ := by
  have e : ∀ {M N : S → J} {m n : S →L[ℂ] S}, (∀ u, E 0 0 (M u) = c (m u)) → (∀ u, E 0 0 (N u) = c (n u)) → ⟪M u - c (m u), N v - c (n v)⟫_ℂ = ⟪M u, N v⟫_ℂ - ⟪m u, n v⟫_ℂ := by
    intro M N m n hM hN
    have a : ⟪M u, c (n v)⟫_ℂ = ⟪m u, n v⟫_ℂ := by rw [← T.yes (n v), ← (T.asks 0).both, hM, c.inner_map_map]
    have b : ⟪c (m u), N v⟫_ℂ = ⟪m u, n v⟫_ℂ := by rw [← T.yes (m u), (T.asks 0).both, hN, c.inner_map_map]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, a, b, c.inner_map_map]; ring
  rw [e T.meanV T.meanW, e T.meanW T.meanV, swap T u v, ContinuousLinearMap.sub_apply, inner_sub_right, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
  have a := T.skewV u (k v)
  have b := T.skewW u (h v)
  rw [a, b]; ring

omit [CompleteSpace S] in
/-- **A clock that hardly moves gives hardly any curvature.** If the two symmetries change the question at most at the speeds `a` and `b`, the curvature is at most `2 a b`. -/
theorem speeds {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ha : ∀ u, ‖K u - c (h u)‖ ≤ a * ‖u‖) (hb : ∀ u, ‖L u - c (k u)‖ ≤ b * ‖u‖) : ‖h * k - k * h‖ ≤ 2 * a * b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set x := (h * k - k * h) v with hx
  by_cases z : ‖x‖ = 0
  · rw [z]; positivity
  have : ‖x‖ * ‖x‖ ≤ ‖x‖ * (2 * a * b * ‖v‖) := by
    calc ‖x‖ * ‖x‖ = ‖⟪x, x⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq]
      _ = ‖⟪K x - c (h x), L v - c (k v)⟫_ℂ - ⟪L x - c (k x), K v - c (h v)⟫_ℂ‖ := by rw [← curve T x v]
      _ ≤ ‖K x - c (h x)‖ * ‖L v - c (k v)‖ + ‖L x - c (k x)‖ * ‖K v - c (h v)‖ := (norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
      _ ≤ (a * ‖x‖) * (b * ‖v‖) + (b * ‖x‖) * (a * ‖v‖) := by gcongr <;> first | exact ha _ | exact hb _
      _ = _ := by ring
  exact le_of_mul_le_mul_left this (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))

/-- **One history over all readings.** Let the averaged energies commute. In a state that both symmetries leave unchanged the rest has one state `ψ s t` at every reading, and it obeys Schrödinger's equation in both
    directions. -/
theorem history (a : h * k = k * h) {Ψ : J} (iV : ∀ s, V s Ψ = Ψ) (iW : ∀ t, W t Ψ = Ψ) :
    ∃ ψ : ℝ → ℝ → S, (∀ s t, E s t Ψ = left V W c h k s t (ψ s t)) ∧ (∀ s t, E s t Ψ = right V W c h k s t (ψ s t)) ∧
      (∀ s t, HasDerivAt (fun s => ψ s t) (h (ψ s t)) s) ∧ ∀ s t, HasDerivAt (fun t => ψ s t) (k (ψ s t)) t := by
  obtain ⟨u, hu⟩ := T.onto (E 0 0 Ψ) ((T.asks 0).twice 0 Ψ)
  have back : ∀ (g : S →L[ℂ] S) (t : ℝ) x, exp ℝ (-t • g) (exp ℝ (t • g) x) = x := fun g t x => by rw [← flow_add, neg_add_cancel, zero_smul, exp_zero]; rfl
  have com : ∀ s t : ℝ, ∀ x, exp ℝ (s • h) (exp ℝ (t • k) x) = exp ℝ (t • k) (exp ℝ (s • h) x) := fun s t x => by
    have : Commute (s • h) (t • k) := ((show Commute h k from a).smul_left _).smul_right _
    exact DFunLike.congr_fun (this.exp ℝ).eq x
  have one : ∀ s t, E s t Ψ = left V W c h k s t (exp ℝ (s • h) (exp ℝ (t • k) u)) := fun s t => by
    have x := (T.second s).shift t 0 Ψ
    have y := (T.first 0).shift s 0 Ψ
    rw [zero_add, iW] at x
    rw [zero_add, iV] at y
    unfold left
    rw [back, back, hu, T.both, y, x]
  refine ⟨fun s t => exp ℝ (s • h) (exp ℝ (t • k) u), one, fun s t => ?_, fun s t => flow h _ s, fun s t => ?_⟩
  · rw [one, agree.mpr a]
  · simp only [com]; exact flow k _ t

#print axioms drift
#print axioms area
#print axioms leg
#print axioms agree
#print axioms apart
#print axioms curve
#print axioms speeds
#print axioms history
end Routes
