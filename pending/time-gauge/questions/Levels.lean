import Bare
import Tones

/- The bare set of questions fixes the time and the law for almost every question. This needs only one thing of the universe: that its energy takes infinitely many values. -/
namespace Levels
open Filter Typical Boundless Enough Bare Kasner Carried Lawful
open scoped InnerProductSpace Topology

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ}

/-- The energy takes the value `l`: there are states whose energy is as close to `l` as one likes. -/
def Level (ι : D →ₗᵢ[ℂ] J) (H : D →ₗ[ℂ] J) (l : ℝ) : Prop := ∀ ε > 0, ∃ x : D, ‖x‖ = 1 ∧ ‖H x - (l : ℂ) • ι x‖ ≤ ε

theorem inj {N : Type*} {l : N → ℝ} (h : Tones.Apart l) : Function.Injective l := fun a b e => by
  by_contra n
  exact n (h a b a a n (by linarith)).2

/-- Infinitely many numbers contain as many as one likes for which all differences are different. -/
theorem choose {A : Set ℝ} (inf : A.Infinite) (n : ℕ) : ∃ l : Fin n → ℝ, (∀ a, l a ∈ A) ∧ Tones.Apart l := by
  induction n with
  | zero => exact ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | succ n ih =>
    obtain ⟨l, hl, ap⟩ := ih
    have il := inj ap
    let bad : Set ℝ := Set.range (fun p : Fin n × Fin n × Fin n => l p.1 + l p.2.1 - l p.2.2) ∪ Set.range fun p : Fin n × Fin n => (l p.1 + l p.2) / 2
    have fb : bad.Finite := (Set.finite_range _).union (Set.finite_range _)
    obtain ⟨x, hx, nb⟩ := inf.exists_notMem_finite fb
    have b₁ : ∀ a b c, x ≠ l a + l b - l c := fun a b c h => nb (Or.inl ⟨(a, b, c), h.symm⟩)
    have b₂ : ∀ a b, x ≠ (l a + l b) / 2 := fun a b h => nb (Or.inr ⟨(a, b), h.symm⟩)
    refine ⟨Fin.cons x l, fun a => by refine Fin.cases ?_ (fun a => ?_) a <;> simp [hx, hl], fun a b a' b' => ?_⟩
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;> refine Fin.cases ?_ (fun a' => ?_) a' <;> refine Fin.cases ?_ (fun b' => ?_) b' <;>
      simp only [Fin.cons_zero, Fin.cons_succ, ne_eq, not_true_eq_false, false_implies, Fin.succ_inj, true_and, and_true]
    · exact fun _ h => absurd (show x = l b + l b - l b by linarith) (b₁ _ _ _)
    · exact fun _ h => il (by linarith)
    · exact fun _ h => absurd (show x = (l a' + l b) / 2 by linarith) (b₂ _ _)
    · exact fun _ h => absurd (show x = l a' + l b - l b' by linarith) (b₁ _ _ _)
    · exact fun _ h => absurd (show x = l a + l a - l a by linarith) (b₁ _ _ _)
    · exact fun _ h => absurd (show x = (l a + l b') / 2 by linarith) (b₂ _ _)
    · exact fun _ h => il (by linarith)
    · exact fun _ h => absurd (show x = l a + l b' - l a' by linarith) (b₁ _ _ _)
    · exact fun n h => absurd (il (by linarith)) n
    · exact fun _ h => absurd (show x = l a + l b' - l b by linarith) (b₁ _ _ _)
    · exact fun _ h => absurd (show x = l a' + l b - l a by linarith) (b₁ _ _ _)
    · exact fun n h => ap a b a' b' n h

variable (w : World V ι U H ψ)
include w

/-- The symmetry does to a state with an almost sharp energy almost the same as a number. -/
theorem drift {x : D} {l ε : ℝ} (h : ‖H x - (l : ℂ) • ι x‖ ≤ ε) (s : ℝ) : ‖V s (ι x) - phase (s * l) • ι x‖ ≤ ε * |s| := by
  have ph : ∀ t : ℝ, HasDerivAt (fun t : ℝ => phase (-(t * l))) (Complex.I * l * phase (-(t * l))) t := fun t => by
    have a : HasDerivAt (fun t : ℝ => -Complex.I * ((-(t * l) : ℝ) : ℂ)) (Complex.I * l) t := by
      have b := ((hasDerivAt_id t).ofReal_comp).const_mul (Complex.I * l)
      refine (b.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      show -Complex.I * ((-(t * l) : ℝ) : ℂ) = Complex.I * l * (t : ℂ)
      push_cast; ring
    have := a.cexp
    rwa [mul_comm] at this
  have dV : ∀ t, HasDerivAt (fun t => V t (ι x)) (V t (-Complex.I • H x)) t := fun t => by
    have z : HasDerivAt (fun r => V r (ι x)) (-Complex.I • H x) (t - t) := by rw [sub_self]; exact w.energy x
    have a := ((V t).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (z.comp_sub_const t t)
    refine a.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    show V r (ι x) = V t (V (r - t) (ι x))
    rw [← w.add, add_sub_cancel]
  have g : ∀ t, HasDerivAt (fun t => phase (-(t * l)) • V t (ι x)) (phase (-(t * l)) • V t (-Complex.I • (H x - (l : ℂ) • ι x))) t := fun t => by
    refine ((ph t).smul (dV t)).congr_deriv ?_
    rw [smul_sub, map_sub, smul_sub, map_smul (V t) (-Complex.I) ((l : ℂ) • ι x), map_smul (V t) (l : ℂ)]
    module
  have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.univ) (C := ε) (fun t _ => (g t).hasDerivWithinAt) (fun t _ => by
    rw [norm_smul, phase_norm, one_mul, (V t).norm_map, norm_smul, norm_neg, Complex.norm_I, one_mul]; exact h) convex_univ (Set.mem_univ 0) (Set.mem_univ s)
  rw [zero_mul, neg_zero, phase_zero, one_smul, w.none, sub_zero, Real.norm_eq_abs] at b
  have e : V s (ι x) - phase (s * l) • ι x = phase (s * l) • (phase (-(s * l)) • V s (ι x) - ι x) := by
    rw [smul_sub, smul_smul, ← phase_add, add_neg_cancel, phase_zero, one_smul]
  rwa [e, norm_smul, phase_norm, one_mul]

/-- The products of states with almost sharp energies. -/
theorem products_lim {N : Type*} [DecidableEq N] {l : N → ℝ} (il : Function.Injective l) {u : ℕ → N → D} (one : ∀ n a, ‖u n a‖ = 1) (near : ∀ n a, ‖H (u n a) - (l a : ℂ) • ι (u n a)‖ ≤ 1 / ((n : ℝ) + 1)) (a b : N) (s : ℝ) :
    Tendsto (fun n => ⟪ι (u n a), V s (ι (u n b))⟫_ℂ) atTop (𝓝 (if a = b then phase (s * l b) else 0)) := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have first : ∀ (a b : N) (s : ℝ), Tendsto (fun n => ⟪ι (u n a), V s (ι (u n b))⟫_ℂ - phase (s * l b) * ⟪u n a, u n b⟫_ℂ) atTop (𝓝 0) := fun a b s => by
    have g : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * |s|) atTop (𝓝 0) := by simpa using small.mul_const |s|
    refine squeeze_zero_norm (fun n => ?_) g
    have a' := norm_inner_le_norm (𝕜 := ℂ) (ι (u n a)) (V s (ι (u n b)) - phase (s * l b) • ι (u n b))
    rw [ι.norm_map, one, one_mul, inner_sub_right, inner_smul_right, ι.inner_map_map] at a'
    exact a'.trans (drift w (near n b) s)
  have second : Tendsto (fun n => ⟪u n a, u n b⟫_ℂ) atTop (𝓝 (if a = b then 1 else 0)) := by
    by_cases h : a = b
    · subst h
      simp only [if_true]
      refine tendsto_const_nhds.congr fun n => ?_
      rw [inner_self_eq_norm_sq_to_K, one]; simp
    · rw [if_neg h]
      -- Let the symmetry act until the two states have opposite signs.
      have d : l a - l b ≠ 0 := sub_ne_zero.mpr fun e => h (il e)
      set r := Real.pi / (l a - l b) with hr
      have c : phase Real.pi = -1 := by
        unfold phase; rw [neg_mul, mul_comm, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      have pp : phase (r * l a) = -phase (r * l b) := by
        rw [show r * l a = Real.pi + r * l b by rw [hr]; field_simp; ring, phase_add, c, neg_one_mul]
      have x := first a b r
      have y := (Complex.continuous_conj.tendsto _).comp (first b a (-r))
      have z := (y.sub x).const_mul (phase (-(r * l b)) * (1 / 2))
      rw [map_zero, sub_zero, mul_zero] at z
      refine z.congr fun n => ?_
      have e : starRingEnd ℂ ⟪ι (u n b), V (-r) (ι (u n a))⟫_ℂ = ⟪ι (u n a), V r (ι (u n b))⟫_ℂ := by
        rw [inner_conj_symm, Untold.adj w, neg_neg]
      have cp : starRingEnd ℂ (phase (-r * l a)) = phase (r * l a) := by
        have := phase_conj (-r * l a)
        have q : phase (r * l a) * phase (-r * l a) = 1 := by rw [← phase_add, show r * l a + -r * l a = 0 by ring, phase_zero]
        have n0 : phase (-r * l a) ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)
        exact mul_right_cancel₀ n0 (this.trans q.symm)
      have q : phase (-(r * l b)) * phase (r * l b) = 1 := by rw [← phase_add, neg_add_cancel, phase_zero]
      simp only [Function.comp_apply]
      rw [map_sub, map_mul, e, inner_conj_symm, cp, pp]
      linear_combination ⟪u n a, u n b⟫_ℂ * q
  have t := (first a b s).add (second.const_mul (phase (s * l b)))
  rw [zero_add, mul_ite, mul_one, mul_zero] at t
  exact t.congr fun n => sub_add_cancel _ _

/-- **There is such a question**, if the energy takes infinitely many values. -/
theorem found (inf : {l | Level ι H l}.Infinite) (k : ℕ) : ∃ q : Fin (k + 2) → D, Good 0 (products V ι q) := by
  obtain ⟨l₀, h₀, ap₀⟩ := choose inf (k + 3)
  let e : Option (Fin (k + 2)) ≃ Fin (k + 3) := (finSuccEquiv (k + 2)).symm
  let l : Option (Fin (k + 2)) → ℝ := l₀ ∘ e
  have ap : Tones.Apart l := fun a b a' b' n h => by
    obtain ⟨x, y⟩ := ap₀ (e a) (e b) (e a') (e b') (fun h => n (e.injective h)) h
    exact ⟨e.injective x, e.injective y⟩
  have ex : ∀ (n : ℕ) (a : Option (Fin (k + 2))), ∃ x : D, ‖x‖ = 1 ∧ ‖H x - (l a : ℂ) • ι x‖ ≤ 1 / ((n : ℝ) + 1) := fun n a => h₀ (e a) _ (by positivity)
  choose u one near' using ex
  let q : ℕ → Fin (k + 2) → D := fun n i => u n (some i) + u n none
  have lim : ∀ s, Tendsto (fun n => products V ι (q n) s) atTop (𝓝 (Tones.model l s)) := fun s => by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have p := products_lim w (inj ap) one near'
    have := ((p (some i) (some j) s).add (p (some i) none s)).add ((p none (some j) s).add (p none none s))
    rw [Tones.model_at]
    simp only [Option.some.injEq, reduceCtorEq, if_false, if_true, add_zero, zero_add] at this
    have e' : (if i = j then phase (s * l (some j)) else 0) = if i = j then phase (s * l (some i)) else 0 := by
      by_cases h : i = j
      · rw [h]
      · rw [if_neg h, if_neg h]
    rw [e'] at this
    refine this.congr fun n => ?_
    show _ = ⟪ι (u n (some i) + u n none), V s (ι (u n (some j) + u n none))⟫_ℂ
    rw [map_add, map_add, map_add, inner_add_left, inner_add_right, inner_add_right]
  obtain ⟨n, hn⟩ := (Enough.near (Tones.good ap) lim).exists
  exact ⟨q n, hn⟩

/-- **In a universe that never comes back, a state that never changes has no finite length**, unless it is zero. -/
theorem unmeasured (l : Untold.Leaves V ι) (ne : ψ ≠ 0) : ¬Continuous ψ := fun c => by
  let Ψ : D →L[ℂ] ℂ := ⟨ψ, c⟩
  have M0 : 0 < ‖Ψ‖ := norm_pos_iff.mpr fun h => ne (LinearMap.ext fun x => DFunLike.congr_fun h x)
  -- A state `x` and the state that it has become are both seen, and in the long run they are at right angles to each other.
  have half : ∀ x : D, 2 * ‖ψ x‖ ^ 2 ≤ ‖Ψ‖ ^ 2 * ‖x‖ ^ 2 := fun x => by
    have a : ∀ t, (2 * ‖ψ x‖) ^ 2 ≤ ‖Ψ‖ ^ 2 * (2 * ‖x‖ ^ 2 + 2 * RCLike.re ⟪ι x, V t (ι x)⟫_ℂ) := fun t => by
      have b : ‖ψ (x + U t x)‖ ≤ ‖Ψ‖ * ‖x + U t x‖ := Ψ.le_opNorm _
      rw [map_add, w.still, ← two_mul, norm_mul, Complex.norm_ofNat] at b
      have n : ‖x + U t x‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * RCLike.re ⟪ι x, V t (ι x)⟫_ℂ := by
        rw [← ι.norm_map, map_add, w.stays, @norm_add_sq ℂ, (V t).norm_map, ι.norm_map]; ring
      rw [← n, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) b 2
    have nb : (comap (fun t : ℝ => |t|) atTop).NeBot := comap_neBot_iff.mpr fun s hs => by
      obtain ⟨b, hb⟩ := mem_atTop_sets.mp hs
      exact ⟨max b 0, hb _ (by rw [abs_of_nonneg (le_max_right _ _)]; exact le_max_left _ _)⟩
    have li : Tendsto (fun t => ‖Ψ‖ ^ 2 * (2 * ‖x‖ ^ 2 + 2 * RCLike.re ⟪ι x, V t (ι x)⟫_ℂ)) (comap (fun t : ℝ => |t|) atTop) (𝓝 (‖Ψ‖ ^ 2 * (2 * ‖x‖ ^ 2 + 2 * RCLike.re (0 : ℂ)))) :=
      (((RCLike.continuous_re.tendsto _).comp (l x x)).const_mul 2 |>.const_add _).const_mul _
    have := ge_of_tendsto' li a
    rw [map_zero, mul_zero, add_zero] at this
    linarith
  have : ‖Ψ‖ ≤ 3 / 4 * ‖Ψ‖ := Ψ.opNorm_le_bound (by positivity) fun x => by
    refine le_of_sq_le_sq ?_ (by positivity)
    have := half x
    have e : (3 / 4 * ‖Ψ‖ * ‖x‖) ^ 2 = 9 / 16 * (‖Ψ‖ ^ 2 * ‖x‖ ^ 2) := by ring
    have p : 0 ≤ ‖Ψ‖ ^ 2 * ‖x‖ ^ 2 := by positivity
    show ‖ψ x‖ ^ 2 ≤ _
    rw [e]; linarith
  linarith

omit w in
theorem not_number (inf : {l | Level ι H l}.Infinite) (μ : ℂ) : ∃ x, H x ≠ μ • ι x := by
  by_contra q; push_neg at q
  refine inf ((Set.finite_singleton μ.re).subset fun l hl => ?_)
  have : ‖μ - l‖ = 0 := le_antisymm (le_of_forall_pos_le_add fun ε e => by
    obtain ⟨x, x1, hx⟩ := hl ε e
    rw [q, ← sub_smul, norm_smul, ι.norm_map, x1, mul_one] at hx
    rwa [zero_add]) (norm_nonneg _)
  rw [norm_eq_zero, sub_eq_zero] at this
  show l = μ.re
  rw [this, Complex.ofReal_re]

/-- **The law is in almost every question.** Take any universe whose energy takes infinitely many values, in a state that never changes and has no finite length. Near every question with `k + 2` "yes" states there is a question that sees
    time and leaves nothing free: any symmetry that moves the questions in the same way gives the same law, and a change of description that keeps the questions is a number on what the clock shows. -/
theorem every (dense : DenseRange ι) (long : ¬Continuous ψ) (inf : {l | Level ι H l}.Infinite) (k : ℕ) :
    Dense {c : Fin (k + 2) → D | Time V ι ψ c ∧ (∀ V' : ℝ → J →ₗᵢ[ℂ] J, Moves (ask V ι c) V' → ∃ z : ℝ → ℂ, ∀ t y φ, ask V ι c y φ = φ → V' t φ = z t • V t φ) ∧
      ∀ W : J →L[ℂ] J, (∀ t x, W (ask V ι c t x) = ask V ι c t (W x)) → ∃ z : ℂ, ∀ Ψ t, ask V ι c t (W Ψ) = z • ask V ι c t Ψ} := by
  obtain ⟨a, ha⟩ := found w inf k
  exact (almost dense long (not_number inf) ha).1.mono fun c hc => ⟨time w hc.1, law w (time w hc.1) hc.1.1 hc.2⟩

/-- **Time and law from the bare set of questions.** Take any universe that never comes back and whose energy takes infinitely many values, in any state that never changes. Near every question with `k + 2` "yes" states there is a question
    that sees time and has this property. Let somebody know nothing but the set of the questions, without order and without numbers, and how much each two of them differ. Every time `t'` that they can give to the questions, with a symmetry
    `V'` of the universe that moves the questions along in this time, is the time `t` up to the zero point, the unit and the direction, and `V'` does to every state with a sharp reading the same as `V`, up to a number. -/
theorem bare (dense : DenseRange ι) (leaves : Untold.Leaves V ι) (ne : ψ ≠ 0) (inf : {l | Level ι H l}.Infinite) (k : ℕ) :
    Dense {c : Fin (k + 2) → D | Time V ι ψ c ∧ ∀ (R : Type) (t : R → ℝ), Function.Bijective t → ∀ (κ : ℝ) (t' : R → ℝ) (E' : ℝ → J →ₗ[ℂ] J) (V' : ℝ → J →ₗᵢ[ℂ] J),
      Solely.Account (fun r => ask V ι c (t r)) (fun a b => ‖Untold.asked V ι c (t a) - Untold.asked V ι c (t b)‖) κ t' E' V' →
        ∃ b s : ℝ, s ≠ 0 ∧ (∀ r, t' r = b + s * t r) ∧ ∃ z : ℝ → ℂ, ∀ x y φ, ask V ι c y φ = φ → V' (s * x) φ = z x • V x φ} := by
  obtain ⟨a, ha⟩ := found w inf k
  exact (almost dense (unmeasured w leaves ne) (not_number inf) ha).1.mono fun c hc => ⟨time w hc.1, fun R t bij κ t' E' V' a' => fixed w leaves (time w hc.1) hc.1.1 hc.2 bij a'⟩

#print axioms choose
#print axioms drift
#print axioms products_lim
#print axioms found
#print axioms unmeasured
#print axioms every
#print axioms bare
end Levels
