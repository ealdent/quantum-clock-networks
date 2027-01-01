import Kicks

/- A second way to say that one occasion is later than another one. The first way (`Upward.Later`) moves the states from the one occasion to the other. A quantum field in more than two dimensions of spacetime does not allow this for curved moments. Here nothing is moved. A question is asked on an occasion, and the same question a little later. Asking it may add energy to the state or draw energy from it. How much it adds can be read from the two answers alone: it is the rate at which the phase between them turns. The occasion `b` is later than `a` if on some way from `a` to `b` no question draws more than a limited amount of energy from a state. No operator for the energy is needed. -/
namespace Drawn
open Filter Topology Complex Layers Upward Kicks
open scoped InnerProductSpace

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {R Q : Type*}

/-- **`b` is later than `a`: on the way no question draws energy without limit.** There is a way `c` of occasions from `a` to `b`. On each occasion of it there are states `D` that come near to all others, out of which the questions do not lead. For these states the questions change at a rate along the way. For each state `x` in `D` there is a limit `m`, such that every question `q` adds at least the energy `m`. The energy that `q` adds is the rate at which the phase between the state after `q` now and the state after `q` a little later turns. -/
def After (E : R → Q → J →L[ℂ] J) (a b : R) : Prop :=
  ∃ c : ℝ → R, c 0 = a ∧ c 1 = b ∧ ∀ s, ∃ D : Set J, Dense D ∧ (∀ q, ∀ x ∈ D, E (c s) q x ∈ D) ∧
    (∀ x ∈ D, ∀ y ∈ D, ∀ q, DifferentiableAt ℝ (fun t => ⟪y, E (c t) q x⟫_ℂ) s) ∧
    ∀ x ∈ D, ∃ m : ℝ, ∀ q, m ≤ (deriv (fun t => ⟪E (c s) q x, E (c t) q x⟫_ℂ) s).im

/-- **The first way to be later implies this one**, if the questions keep the length of every state. So a lowest energy of the motions is a special case, and motions are not needed. -/
theorem weaker {E : R → Q → J →L[ℂ] J} (iso : ∀ r q x y, ⟪E r q x, E r q y⟫_ℂ = ⟪x, y⟫_ℂ) {a b : R} (h : Later E a b) : After E a b := by
  obtain ⟨c, V, D, ca, cb, -, mv, de, stay, di, m, hm⟩ := h
  refine ⟨c, ca, cb, fun s => ⟨V s '' D, (V s).surjective.denseRange.dense_image (V s).continuous de, ?_, ?_, ?_⟩⟩
  · rintro q _ ⟨x, hx, rfl⟩
    exact ⟨E a q x, stay q x hx, mv s q x⟩
  all_goals
    have go : ∀ {f : ℝ → J} {v : J}, HasDerivAt f v s → HasDerivAt (fun ε => f (s + ε)) v 0 := fun {f v} hf => HasDerivAt.comp_const_add s 0 (by rwa [add_zero])
    have steady : ∀ z, Tendsto (fun ε => (V (s + ε)).symm z) (𝓝 0) (𝓝 ((V (s + 0)).symm z)) := fun z => by
      have h₁ := strong (V := fun ε => V (s + ε)) de (fun x hx => (go (di x hx s).hasDerivAt).differentiableAt) ((V (s + 0)).symm z)
      rw [tendsto_iff_norm_sub_tendsto_zero] at h₁ ⊢
      refine h₁.congr fun ε => ?_
      rw [(V (s + 0)).apply_symm_apply, ← (V (s + ε)).norm_map ((V (s + ε)).symm z - _), map_sub, (V (s + ε)).apply_symm_apply, norm_sub_rev]
    have back : ∀ x ∈ D, HasDerivAt (fun t => (V t).symm (V s x)) (-(V s).symm (deriv (fun t => V t x) s)) s := fun x hx => by
      have h₂ : HasDerivAt (fun ε => (V (s + ε)).symm (V (s + ε) x)) (0 : J) 0 := (hasDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (Eventually.of_forall fun ε => (V (s + ε)).symm_apply_apply x)
      have := carry_back (U := fun ε => (V (s + ε)).symm) steady (go (di x hx s).hasDerivAt) h₂
      simp only [add_zero, zero_sub] at this
      exact shift this
    have turn : ∀ x ∈ D, ∀ y ∈ D, ∀ q, HasDerivAt (fun t => ⟪V s y, E (c t) q (V s x)⟫_ℂ) (⟪y, E a q (-(V s).symm (deriv (fun t => V t x) s))⟫_ℂ + ⟪-(V s).symm (deriv (fun t => V t y) s), E a q x⟫_ℂ) s := fun x hx y hy q => by
      have h₃ := (back y hy).inner ℂ (((E a q).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (back x hx))
      simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', (V s).symm_apply_apply] at h₃
      refine h₃.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      show ⟪V s y, E (c t) q (V s x)⟫_ℂ = ⟪(V t).symm (V s y), E a q ((V t).symm (V s x))⟫_ℂ
      rw [← (V t).inner_map_map ((V t).symm (V s y)), mv, (V t).apply_symm_apply, (V t).apply_symm_apply]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ q
    exact (turn x hx y hy q).differentiableAt
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨m * ‖x‖ ^ 2 - (⟪V s x, -I • deriv (fun t => V t x) s⟫_ℂ).re, fun q => ?_⟩
    have e : ∀ t, ⟪E (c s) q (V s x), E (c t) q (V s x)⟫_ℂ = ⟪V s (E a q x), E (c t) q (V s x)⟫_ℂ := fun t => by rw [mv]
    simp only [e]
    rw [(turn x hx _ (stay q x hx) q).deriv, iso]
    have low := hm _ (stay q x hx) s _ (di _ (stay q x hx) s).hasDerivAt
    have len : ‖E a q x‖ = ‖x‖ := by
      have := iso a q x x
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
      have : ‖E a q x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast this
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
    rw [len] at low
    have flip : ∀ u v, ⟪(V s).symm u, v⟫_ℂ = ⟪u, V s v⟫_ℂ := fun u v => by rw [← (V s).inner_map_map, (V s).apply_symm_apply]
    have flip' : ∀ u v, ⟪v, (V s).symm u⟫_ℂ = ⟪V s v, u⟫_ℂ := fun u v => by rw [← (V s).inner_map_map, (V s).apply_symm_apply]
    rw [inner_neg_right, inner_neg_left, flip, flip', ← inner_conj_symm (deriv (fun t => V t (E a q x)) s)]
    rw [inner_smul_right] at low ⊢
    simp only [neg_re, neg_im, add_im, mul_re, conj_im, I_re, I_im] at low ⊢
    linarith

variable {K : Type*} [AddCommGroup K] [Module ℝ K] {W : K → J ≃ₗᵢ[ℂ] J} {σ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ}

theorem undo (w : Weyl W σ) (k : K) (x : J) : W (-k) (W k x) = x := by
  rw [w.add, map_neg, LinearMap.neg_apply, w.self, neg_zero, ofReal_zero, mul_zero, exp_zero, one_smul, neg_add_cancel, w.zero]

theorem across (w : Weyl W σ) (k : K) (x y : J) : ⟪W k x, y⟫_ℂ = ⟪x, W (-k) y⟫_ℂ := by
  rw [← (W (-k)).inner_map_map (W k x), undo w]

/-- The disturbance changes at a rate, if the answers do. -/
theorem turns (w : Weyl W σ) {h : ℝ → K} {D : Set J} (stay : ∀ k, ∀ x ∈ D, W k x ∈ D) (di : ∀ x ∈ D, ∀ y ∈ D, DifferentiableAt ℝ (fun ε => ⟪y, W (h ε) x⟫_ℂ) 0) {x : J} (xD : x ∈ D) (x0 : x ≠ 0) (k : K) :
    ∃ d, HasDerivAt (fun ε => σ (h ε) k) d 0 := by
  have phase : ∀ k, ∃ c, HasDerivAt (fun ε => exp (I * (2 * σ (h ε) k : ℝ))) c 0 := fun k => by
    have p₁ := (di _ (stay k x xD) _ (stay k _ (stay (h 0) x xD))).hasDerivAt
    have p₂ := (di x xD _ (stay (h 0) x xD)).hasDerivAt
    have nz : ⟪W (h 0) x, W (h 0) x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr fun e => x0 ((W _).map_eq_zero_iff.mp e)
    refine ⟨_, (p₁.div p₂ nz).congr_of_eventuallyEq ?_⟩
    filter_upwards [p₂.continuousAt.eventually_ne nz] with ε hε
    show _ = ⟪W k (W (h 0) x), W (h ε) (W k x)⟫_ℂ / ⟪W (h 0) x, W (h ε) x⟫_ℂ
    rw [w.swap (h ε) k, inner_smul_right, (W k).inner_map_map, mul_div_assoc, div_self hε, mul_one]
  have cont : ∀ k, Tendsto (fun ε => σ (h ε) k - σ (h 0) k) (𝓝 0) (𝓝 0) := fun k => settle fun t => by
    obtain ⟨c, hc⟩ := phase ((t / 2) • k)
    have := hc.continuousAt.tendsto.mul_const (exp (-(I * (t * σ (h 0) k : ℝ))))
    simp only [← exp_add, map_smul, smul_eq_mul] at this
    refine (this.congr fun ε => ?_).trans (le_of_eq ?_)
    · congr 1; push_cast; ring
    · congr 1
      rw [← exp_zero]; congr 1; push_cast; ring
  obtain ⟨c, hc⟩ := phase k
  obtain ⟨d, hd⟩ := angle (f := fun ε => 2 * (σ (h ε) k - σ (h 0) k)) (by show 2 * (σ (h 0) k - σ (h 0) k) = 0; rw [sub_self, mul_zero]) (by simpa using (cont k).const_mul 2)
    ((hc.mul_const (exp (-(I * (2 * σ (h 0) k : ℝ))))).congr_of_eventuallyEq (Eventually.of_forall fun ε => by
      show exp (I * (2 * (σ (h ε) k - σ (h 0) k) : ℝ)) = exp (I * (2 * σ (h ε) k : ℝ)) * exp (-(I * (2 * σ (h 0) k : ℝ)))
      rw [← exp_add]; congr 1; push_cast; ring))
  refine ⟨d / 2, ((hd.div_const 2).add_const (σ (h 0) k)).congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)⟩
  show σ (h ε) k = 2 * (σ (h ε) k - σ (h 0) k) / 2 + σ (h 0) k
  ring

/-- The answers to a question now and a little later, as a phase and an overlap. -/
theorem answers (w : Weyl W σ) (h g : K) (x : J) : ⟪W h x, W g x⟫_ℂ = exp (I * (σ g h : ℝ)) * ⟪x, W (g - h) x⟫_ℂ := by
  rw [across w, w.add, inner_smul_right, map_neg, LinearMap.neg_apply, ← w.anti, neg_add_eq_sub]

/-- **What a question and the opposite question add together.** It is the energy that the added waves have without quantum theory. -/
theorem both (w : Weyl W σ) {h : ℝ → K} {ρ : ℝ} (hρ : HasDerivAt (fun ε => σ (h ε) (h 0)) ρ 0) {x : J} (di : DifferentiableAt ℝ (fun ε => ⟪W (h 0) x, W (h ε) x⟫_ℂ) 0) :
    (deriv (fun ε => ⟪W (h 0) x, W (h ε) x⟫_ℂ) 0).im + (deriv (fun ε => ⟪W (-h 0) x, W (-h ε) x⟫_ℂ) 0).im = 2 * (ρ * ‖x‖ ^ 2) := by
  let u : ℝ → ℂ := fun ε => ⟪x, W (h ε - h 0) x⟫_ℂ
  have u0 : u 0 = (‖x‖ : ℂ) ^ 2 := by show ⟪x, W (h 0 - h 0) x⟫_ℂ = _; rw [sub_self, w.zero, inner_self_eq_norm_sq_to_K]; rfl
  have turn : ∀ s : ℝ, HasDerivAt (fun ε => exp (I * (s * σ (h ε) (h 0) : ℝ))) (I * (s * ρ : ℝ)) 0 := fun s => by
    have := (((hρ.const_mul s).ofReal_comp).const_mul I).cexp
    simpa only [w.self, mul_zero, ofReal_zero, exp_zero, one_mul] using this
  obtain ⟨u', hu⟩ : ∃ u', HasDerivAt u u' 0 := by
    refine ⟨_, ((turn (-1)).mul di.hasDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)⟩
    show u ε = exp (I * (-1 * σ (h ε) (h 0) : ℝ)) * ⟪W (h 0) x, W (h ε) x⟫_ℂ
    rw [answers w, ← mul_assoc, ← exp_add]
    have : I * ((-1 * σ (h ε) (h 0) : ℝ) : ℂ) + I * (σ (h ε) (h 0) : ℝ) = 0 := by push_cast; ring
    rw [this, exp_zero, one_mul]
  have cu : HasDerivAt (fun ε => (starRingEnd ℂ) (u ε)) ((starRingEnd ℂ) u') 0 := conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hu
  have e₀ : exp (I * (1 * σ (h 0) (h 0) : ℝ)) = 1 := by rw [w.self, mul_zero, ofReal_zero, mul_zero, exp_zero]
  have d₁ : deriv (fun ε => ⟪W (h 0) x, W (h ε) x⟫_ℂ) 0 = I * (1 * ρ : ℝ) * u 0 + 1 * u' := by
    rw [← e₀]
    refine (((turn 1).mul hu).congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)).deriv
    show _ = exp (I * (1 * σ (h ε) (h 0) : ℝ)) * u ε
    rw [answers w, one_mul]
  have d₂ : deriv (fun ε => ⟪W (-h 0) x, W (-h ε) x⟫_ℂ) 0 = I * (1 * ρ : ℝ) * (starRingEnd ℂ) (u 0) + 1 * (starRingEnd ℂ) u' := by
    rw [← e₀]
    refine (((turn 1).mul cu).congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)).deriv
    show _ = exp (I * (1 * σ (h ε) (h 0) : ℝ)) * (starRingEnd ℂ) (u ε)
    rw [answers w, one_mul, map_neg, map_neg, LinearMap.neg_apply, neg_neg, inner_conj_symm, across w, show -h ε - -h 0 = -(h ε - h 0) by abel]
  have c0 : (starRingEnd ℂ) (u 0) = (‖x‖ : ℂ) ^ 2 := by rw [u0, map_pow, conj_ofReal]
  rw [d₁, d₂, c0, u0, ← ofReal_pow]
  simp only [add_im, mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im, conj_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add]
  ring

/-- **What `After` says about a field without forces.** On every occasion `r` the same questions `q` are asked, with the weights `ι r q`. If on the way no question draws energy without limit, then the energy without quantum theory has a rate for any two questions and is never negative for one question. -/
theorem forward [Nontrivial J] [AddCommGroup Q] [Module ℝ Q] (w : Weyl W σ) {ι : R → Q ≃ₗ[ℝ] K} {a b : R} (h : After (fun r q => (W (ι r q)).toContinuousLinearEquiv.toContinuousLinearMap) a b) :
    ∃ c : ℝ → R, c 0 = a ∧ c 1 = b ∧ ∀ s q q', ∃ d, HasDerivAt (fun t => σ (ι (c t) q) (ι (c s) q')) d s ∧ (q = q' → 0 ≤ d) := by
  obtain ⟨c, ca, cb, all⟩ := h
  refine ⟨c, ca, cb, fun s q q' => ?_⟩
  obtain ⟨D, de, stay, di, low⟩ := all s
  have stay : ∀ k, ∀ x ∈ D, W k x ∈ D := fun k x hx => by
    have : W (ι (c s) ((ι (c s)).symm k)) x ∈ D := stay _ x hx
    rwa [(ι (c s)).apply_symm_apply] at this
  have di : ∀ x ∈ D, ∀ y ∈ D, ∀ q, DifferentiableAt ℝ (fun t => ⟪y, W (ι (c t) q) x⟫_ℂ) s := di
  have low : ∀ x ∈ D, ∃ m : ℝ, ∀ q, m ≤ (deriv (fun t => ⟪W (ι (c s) q) x, W (ι (c t) q) x⟫_ℂ) s).im := low
  obtain ⟨y₀, y₀0⟩ := exists_ne (0 : J)
  obtain ⟨x, x0, xD⟩ := de.inter_open_nonempty {0}ᶜ isOpen_compl_singleton ⟨y₀, y₀0⟩
  have x0 : x ≠ 0 := x0
  have go : ∀ {f : ℝ → ℂ}, DifferentiableAt ℝ f s → DifferentiableAt ℝ (fun ε => f (s + ε)) 0 := fun {f} hf => (HasDerivAt.comp_const_add s 0 (by rw [add_zero]; exact hf.hasDerivAt)).differentiableAt
  obtain ⟨d, hd⟩ := turns w (h := fun ε => ι (c (s + ε)) q) stay (fun x hx y hy => go (di x hx y hy q)) xD x0 (ι (c s) q')
  refine ⟨d, shift hd, ?_⟩
  rintro rfl
  obtain ⟨m, hm⟩ := low x xD
  have key : ∀ n : ℕ, 2 * m ≤ (n : ℝ) ^ 2 * (2 * (d * ‖x‖ ^ 2)) + n * 0 + 0 := fun n => by
    have hn : HasDerivAt (fun ε => σ ((fun ε => ι (c (s + ε)) ((n : ℝ) • q)) ε) ((fun ε => ι (c (s + ε)) ((n : ℝ) • q)) 0)) ((n : ℝ) * ((n : ℝ) * d)) 0 := by
      refine ((hd.const_mul (n : ℝ)).const_mul (n : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)
      show σ (ι (c (s + ε)) ((n : ℝ) • q)) (ι (c (s + 0)) ((n : ℝ) • q)) = n * (n * σ (ι (c (s + ε)) q) (ι (c s) q))
      rw [add_zero, map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    have sh : ∀ f : ℝ → ℂ, deriv (fun ε => f (s + ε)) 0 = deriv f s := fun f => by rw [deriv_comp_const_add, add_zero]
    have := both w hn (x := x) (go (di x xD _ (by show W (ι (c (s + 0)) ((n : ℝ) • q)) x ∈ D; exact stay _ x xD) ((n : ℝ) • q)))
    simp only [add_zero] at this
    rw [sh fun t => ⟪W (ι (c s) ((n : ℝ) • q)) x, W (ι (c t) ((n : ℝ) • q)) x⟫_ℂ, sh fun t => ⟪W (-ι (c s) ((n : ℝ) • q)) x, W (-ι (c t) ((n : ℝ) • q)) x⟫_ℂ] at this
    have h₁ := hm ((n : ℝ) • q)
    have h₂ := hm (-((n : ℝ) • q))
    simp only [map_neg] at h₂
    linarith
  have := square key
  have pos : 0 < ‖x‖ ^ 2 := by positivity
  by_contra no
  push_neg at no
  nlinarith

variable {M M' : Type*} [TopologicalSpace M] [PartialOrder M] [TopologicalSpace M'] [PartialOrder M'] {E : R → Q → J →L[ℂ] J} {P : R → Set M} {P' : R → Set M'}

/-- An account of the bare questions by a spacetime `M`. One occasion is later than another one, by the energy that the questions add, if and only if its moment is nowhere earlier. -/
structure Account (E : R → Q → J →L[ℂ] J) (P : R → Set M) : Prop where
  moments : Moments P
  order : ∀ a b, After E a b ↔ P a ⊆ P b

/-- **Spacetime comes out of the bare questions**, also if no energy operator and no motion of the states is known. -/
theorem emerges [T2Space M] [T2Space M'] (a : Account E P) (a' : Account E P') (n : Nudges P) (n' : Nudges P') :
    ∃ θ : M ≃ₜ M', (∀ p q, p ≤ q ↔ θ p ≤ θ q) ∧ ∀ r p, p ∈ P r ↔ θ p ∈ P' r :=
  same a.moments a'.moments n n' fun r s => (a.order r s).symm.trans (a'.order r s)

#print axioms weaker
#print axioms both
#print axioms forward
#print axioms emerges
end Drawn
