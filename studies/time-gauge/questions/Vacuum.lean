import Drawn
import Mathlib.Analysis.SpecialFunctions.Sqrt

/- When a free quantum field allows to go on. The field is in its vacuum, or in a state that comes from the vacuum by finitely many waves. A question adds a wave to it. Along the way the wave has an energy without quantum theory, `ρ q`, and this is not negative. The field may give energy back, but only in proportion to the square root of `ρ q`. So there is a limit to the energy that any question can draw from the state. No bound on the energy density of the field is used, and such bounds do not hold in more than two dimensions of spacetime. -/
namespace Vacuum
open Filter Topology Complex Upward Kicks Drawn
open scoped InnerProductSpace

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {R Q : Type*} {K : Type*} [AddCommGroup K] [Module ℝ K] {W : K → J ≃ₗᵢ[ℂ] J} {σ μ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ}

/-- **The vacuum `Ω` of a free field.** The answers to all questions have a normal distribution in it, with the spread `μ`, and the states that come from it by waves come near to all states. -/
structure Rest (W : K → J ≃ₗᵢ[ℂ] J) (μ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ) (Ω : J) : Prop where
  sym : ∀ h k, μ h k = μ k h
  mean : ∀ h, ⟪Ω, W h Ω⟫_ℂ = Real.exp (-(μ h h / 2))
  all : Dense (Submodule.span ℂ (Set.range fun h => W h Ω) : Set J)

/-- **The energy of the waves without quantum theory at the time `s`.** `h q t` is the wave that the question `q` adds at the time `t`. Its energy is `ρ q`. For any other wave `f`, the disturbance and the common spread of `h q t` and `f` change at rates that are bounded by the root of `ρ q`. -/
structure Flows (σ μ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ) (h : Q → ℝ → K) (ρ : Q → ℝ) (s : ℝ) : Prop where
  pos : ∀ q, 0 ≤ ρ q
  self : ∀ q, HasDerivAt (fun t => σ (h q t) (h q s)) (ρ q) s
  still : ∀ q, HasDerivAt (fun t => μ (h q t - h q s) (h q t - h q s)) 0 s
  other : ∀ f, ∃ C, 0 ≤ C ∧ ∀ q, ∃ a b, HasDerivAt (fun t => σ (h q t) f) a s ∧ HasDerivAt (fun t => μ (h q t) f) b s ∧ |a| ≤ C * √(ρ q) ∧ |b| ≤ C * √(ρ q)

/-- **The energy that a wave carries through a moment.** For a free field the rates have a common origin. `v f` is the strength of the wave `f` on the moment at the time `s`: at every place it is made of the rate and the slope of `f` there, times the root of how far the place is moved on. Its square is the energy. `v' f` is the same for the wave that belongs to `f` in the vacuum. -/
structure Carries {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v v' : K → V) (σ μ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ) (h : Q → ℝ → K) (s : ℝ) : Prop where
  kick : ∀ q f, HasDerivAt (fun t => σ (h q t) f) ⟪v (h q s), v f⟫_ℝ s
  spread : ∀ q f, HasDerivAt (fun t => μ (h q t) f) ⟪v (h q s), v' f⟫_ℝ s
  still : ∀ q, HasDerivAt (fun t => μ (h q t - h q s) (h q t - h q s)) 0 s

omit [NormedAddCommGroup J] [InnerProductSpace ℂ J] in
theorem flows {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v v' : K → V} {h : Q → ℝ → K} {s : ℝ} (c : Carries v v' σ μ h s) : Flows σ μ h (fun q => ‖v (h q s)‖ ^ 2) s where
  pos := fun q => sq_nonneg _
  self := fun q => (c.kick q (h q s)).congr_deriv (real_inner_self_eq_norm_sq _)
  still := c.still
  other := fun f => by
    refine ⟨max ‖v f‖ ‖v' f‖, le_max_of_le_left (norm_nonneg _), fun q => ⟨_, _, c.kick q f, c.spread q f, ?_, ?_⟩⟩
    · rw [Real.sqrt_sq (norm_nonneg _), mul_comm]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
    · rw [Real.sqrt_sq (norm_nonneg _), mul_comm]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))

variable {Ω : J} {h : Q → ℝ → K} {ρ : Q → ℝ} {s : ℝ}

/-- The states that come from the vacuum by finitely many waves. -/
def Made (W : K → J ≃ₗᵢ[ℂ] J) (Ω : J) : Submodule ℂ J := Submodule.span ℂ (Set.range fun h => W h Ω)

theorem made (w : Weyl W σ) (k : K) {x : J} (hx : x ∈ Made W Ω) : W k x ∈ Made W Ω := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    show W k (W f Ω) ∈ Made W Ω
    rw [w.add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k + f, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- The overlap of `y` with the state `x` after the change of a question. It changes at a rate that is bounded by the root of the energy. -/
def Mild (W : K → J ≃ₗᵢ[ℂ] J) (h : Q → ℝ → K) (ρ : Q → ℝ) (s : ℝ) (y x : J) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ q, ∃ l, HasDerivAt (fun t => ⟪y, W (h q t - h q s) x⟫_ℂ) l s ∧ ‖l‖ ≤ C * √(ρ q)

theorem waves (w : Weyl W σ) (o : Rest W μ Ω) (fl : Flows σ μ h ρ s) (g f : K) : Mild W h ρ s (W g Ω) (W f Ω) := by
  obtain ⟨C₁, C₁0, h₁⟩ := fl.other f
  obtain ⟨C₂, C₂0, h₂⟩ := fl.other g
  obtain ⟨C₃, C₃0, h₃⟩ := fl.other (f - g)
  let c : ℂ := ⟪W g Ω, W f Ω⟫_ℂ
  refine ⟨(C₁ + C₂ + C₃) * ‖c‖, by positivity, fun q => ?_⟩
  obtain ⟨a₁, -, d₁, -, b₁, -⟩ := h₁ q
  obtain ⟨a₂, -, d₂, -, b₂, -⟩ := h₂ q
  obtain ⟨-, b, -, d₃, -, b₃⟩ := h₃ q
  have eq : ∀ k, ⟪W g Ω, W k (W f Ω)⟫_ℂ = exp (I * (σ k f + σ k g - σ g f : ℝ) + (-(μ k k + 2 * μ k (f - g) + μ (f - g) (f - g)) / 2 : ℝ)) := fun k => by
    rw [across w, w.add k f, map_smul, w.add (-g) (k + f), smul_smul, inner_smul_right, show -g + (k + f) = k + (f - g) by abel, o.mean, ofReal_exp, ← exp_add, ← exp_add]
    congr 1
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, o.sym (f - g) k, w.anti g k]
    push_cast
    ring
  have dθ : HasDerivAt (fun t => σ (h q t - h q s) f + σ (h q t - h q s) g - σ g f) (a₁ + a₂) s := by
    have := ((d₁.sub_const (σ (h q s) f)).add (d₂.sub_const (σ (h q s) g))).sub_const (σ g f)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [map_sub, LinearMap.sub_apply, Pi.add_apply]
  have dr : HasDerivAt (fun t => -(μ (h q t - h q s) (h q t - h q s) + 2 * μ (h q t - h q s) (f - g) + μ (f - g) (f - g)) / 2) (-b) s := by
    have := ((((fl.still q).add ((d₃.sub_const (μ (h q s) (f - g))).const_mul 2)).add_const (μ (f - g) (f - g))).neg).div_const 2
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (by ring)
    show _ = -(μ (h q t - h q s) (h q t - h q s) + 2 * (μ (h q t) (f - g) - μ (h q s) (f - g)) + μ (f - g) (f - g)) / 2
    rw [show μ (h q t - h q s) (f - g) = μ (h q t) (f - g) - μ (h q s) (f - g) by rw [μ.map_sub, LinearMap.sub_apply]]
  have d := ((dθ.ofReal_comp.const_mul I).add dr.ofReal_comp).cexp
  have at_s : ⟪W g Ω, W (h q s - h q s) (W f Ω)⟫_ℂ = c := by rw [sub_self, w.zero]
  rw [eq] at at_s
  refine ⟨_, d.congr_of_eventuallyEq (Eventually.of_forall fun t => eq _), ?_⟩
  have e : exp ((fun t => I * ((σ (h q t - h q s) f + σ (h q t - h q s) g - σ g f : ℝ) : ℂ)) s + ((-(μ (h q s - h q s) (h q s - h q s) + 2 * μ (h q s - h q s) (f - g) + μ (f - g) (f - g)) / 2 : ℝ) : ℂ)) = c := at_s
  refine (norm_mul_le _ _).trans ?_
  have n₁ : ‖I * ((a₁ + a₂ : ℝ) : ℂ) + ((-b : ℝ) : ℂ)‖ ≤ (C₁ + C₂ + C₃) * √(ρ q) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    have := abs_add_le a₁ a₂
    nlinarith
  calc _ ≤ ‖c‖ * ((C₁ + C₂ + C₃) * √(ρ q)) := mul_le_mul (le_of_eq (congrArg norm e)) n₁ (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

theorem mild (w : Weyl W σ) (o : Rest W μ Ω) (fl : Flows σ μ h ρ s) {y x : J} (hy : y ∈ Made W Ω) (hx : x ∈ Made W Ω) : Mild W h ρ s y x := by
  have zero : ∀ y x : J, y = 0 ∨ x = 0 → Mild W h ρ s y x := fun y x z => ⟨0, le_rfl, fun q => ⟨0, (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t => by
    rcases z with rfl | rfl
    · exact inner_zero_left _
    · show ⟪y, W _ 0⟫_ℂ = 0; rw [map_zero, inner_zero_right]), by rw [norm_zero, zero_mul]⟩⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      exact waves w o fl g f
    | zero => exact zero _ _ (Or.inl rfl)
    | add y y' _ _ hy hy' =>
      obtain ⟨C, C0, h₁⟩ := hy
      obtain ⟨C', C0', h₂⟩ := hy'
      refine ⟨C + C', add_nonneg C0 C0', fun q => ?_⟩
      obtain ⟨l, hl, n⟩ := h₁ q
      obtain ⟨l', hl', n'⟩ := h₂ q
      exact ⟨l + l', (hl.add hl').congr_of_eventuallyEq (Eventually.of_forall fun t => inner_add_left _ _ _), (norm_add_le _ _).trans (by linarith)⟩
    | smul c y _ hy =>
      obtain ⟨C, C0, h₁⟩ := hy
      refine ⟨‖c‖ * C, by positivity, fun q => ?_⟩
      obtain ⟨l, hl, n⟩ := h₁ q
      exact ⟨(starRingEnd ℂ) c * l, (hl.const_mul _).congr_of_eventuallyEq (Eventually.of_forall fun t => inner_smul_left _ _ _), by
        rw [norm_mul, RCLike.norm_conj, mul_assoc]; exact mul_le_mul_of_nonneg_left n (norm_nonneg _)⟩
  | zero => exact zero _ _ (Or.inr rfl)
  | add x x' _ _ hx hx' =>
    obtain ⟨C, C0, h₁⟩ := hx
    obtain ⟨C', C0', h₂⟩ := hx'
    refine ⟨C + C', add_nonneg C0 C0', fun q => ?_⟩
    obtain ⟨l, hl, n⟩ := h₁ q
    obtain ⟨l', hl', n'⟩ := h₂ q
    exact ⟨l + l', (hl.add hl').congr_of_eventuallyEq (Eventually.of_forall fun t => by show ⟪y, W _ (x + x')⟫_ℂ = _ + _; rw [map_add, inner_add_right]), (norm_add_le _ _).trans (by linarith)⟩
  | smul c x _ hx =>
    obtain ⟨C, C0, h₁⟩ := hx
    refine ⟨‖c‖ * C, by positivity, fun q => ?_⟩
    obtain ⟨l, hl, n⟩ := h₁ q
    exact ⟨c * l, (hl.const_mul c).congr_of_eventuallyEq (Eventually.of_forall fun t => by show ⟪y, W _ (c • x)⟫_ℂ = _; rw [map_smul, inner_smul_right]), by
      rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left n (norm_nonneg _)⟩

/-- **The field allows to go on.** On every occasion `r` the same questions `q` are asked, with the weights `ι r q`. Let there be a way from `a` to `b` on which the energy of the waves without quantum theory is never negative. Then no question draws energy without limit on this way, so `b` is later than `a`. -/
theorem allows [AddCommGroup Q] [Module ℝ Q] (w : Weyl W σ) (o : Rest W μ Ω) {ι : R → Q ≃ₗ[ℝ] K} {a b : R} {c : ℝ → R} (ca : c 0 = a) (cb : c 1 = b) (fl : ∀ s, ∃ ρ, Flows σ μ (fun q t => ι (c t) q) ρ s) :
    After (fun r q => (W (ι r q)).toContinuousLinearEquiv.toContinuousLinearMap) a b := by
  refine ⟨c, ca, cb, fun s => ⟨Made W Ω, o.all, fun q x hx => made w _ hx, fun x hx y hy q => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨ρ, fl⟩ := fl s
    obtain ⟨C, -, hC⟩ := mild w o fl (made w (-(ι (c s) q)) hy) hx
    obtain ⟨l, hl, -⟩ := hC q
    obtain ⟨C', -, hC'⟩ := fl.other (ι (c s) q)
    have dφ := (((fl.self q).ofReal_comp).const_mul I).cexp
    refine ((dφ.mul hl).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).differentiableAt
    show ⟪y, W (ι (c t) q) x⟫_ℂ = exp (I * (σ (ι (c t) q) (ι (c s) q) : ℝ)) * ⟪W (-(ι (c s) q)) y, W (ι (c t) q - ι (c s) q) x⟫_ℂ
    rw [across w, neg_neg, w.add, add_sub_cancel, map_sub, w.self, sub_zero, inner_smul_right, ← mul_assoc, ← exp_add, w.anti (ι (c s) q)]
    rw [ofReal_neg, mul_neg, add_neg_cancel, exp_zero, one_mul]
  · obtain ⟨ρ, fl⟩ := fl s
    obtain ⟨C, C0, hC⟩ := mild w o fl hx hx
    refine ⟨-(C ^ 2 / (4 * ‖x‖ ^ 2)), fun q => ?_⟩
    obtain ⟨l, hl, n⟩ := hC q
    have dφ := (((fl.self q).ofReal_comp).const_mul I).cexp
    have at_s : ⟪x, W (ι (c s) q - ι (c s) q) x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [sub_self, w.zero, inner_self_eq_norm_sq_to_K, ofReal_pow]; rfl
    have d : deriv (fun t => ⟪W (ι (c s) q) x, W (ι (c t) q) x⟫_ℂ) s = I * (ρ q : ℝ) * ((‖x‖ ^ 2 : ℝ) : ℂ) + l := by
      have := (dφ.mul hl).congr_of_eventuallyEq (f₁ := fun t => ⟪W (ι (c s) q) x, W (ι (c t) q) x⟫_ℂ) (Eventually.of_forall fun t => answers w _ _ x)
      rw [this.deriv, at_s, w.self, ofReal_zero, mul_zero, exp_zero, one_mul, one_mul]
    show _ ≤ (deriv (fun t => ⟪W (ι (c s) q) x, W (ι (c t) q) x⟫_ℂ) s).im
    have im : (I * (ρ q : ℝ) * ((‖x‖ ^ 2 : ℝ) : ℂ) + l).im = ρ q * ‖x‖ ^ 2 + l.im := by
      simp only [add_im, mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add]
    rw [d, im]
    have h₁ : -(C * √(ρ q)) ≤ l.im := (abs_le.mp ((abs_im_le_norm l).trans n)).1
    have h₂ := Real.sq_sqrt (fl.pos q)
    by_cases x0 : ‖x‖ = 0
    · have : l = 0 := by
        have zx : x = 0 := norm_eq_zero.mp x0
        refine hl.unique ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
        show ⟪x, _⟫_ℂ = 0
        rw [zx, inner_zero_left]
      rw [this, x0]; simp
    · have p : 0 < ‖x‖ ^ 2 := by positivity
      have : C ^ 2 / (4 * ‖x‖ ^ 2) * (4 * ‖x‖ ^ 2) = C ^ 2 := div_mul_cancel₀ _ (by positivity)
      have sq : 0 * (4 * ‖x‖ ^ 2) ≤ (√(ρ q) ^ 2 * ‖x‖ ^ 2 - C * √(ρ q) + C ^ 2 / (4 * ‖x‖ ^ 2)) * (4 * ‖x‖ ^ 2) := by
        rw [zero_mul, add_mul, this]
        refine (sq_nonneg (2 * ‖x‖ ^ 2 * √(ρ q) - C)).trans (le_of_eq ?_)
        ring
      have := le_of_mul_le_mul_right sq (by positivity)
      rw [h₂] at this
      linarith

#print axioms mild
#print axioms allows
end Vacuum
