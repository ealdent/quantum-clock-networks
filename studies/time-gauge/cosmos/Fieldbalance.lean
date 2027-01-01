import Fieldslopes

/- **The state itself is not small against its energy.**

**What is proved.** The energy at a size is a slope in the size, a number times the weight of the state, and a small part of the energy of the slopes (`balance`). Added up over the sizes from `α'` to `β'`, the slope gives only two terms at the ends, and these are small for large `K`. So the state and its slopes at every size from `α` to `β` are at most a fixed number times the state between `α'` and `β'` (`held`). The number depends only on the bounds that are collected in `Good` and on the bound of the momenta at one size.

**What this does not show.** Without a bound on the momenta at one size nothing is shown. -/
namespace Fieldbalance
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Fieldenergy Fieldslopes

variable {n : ℕ}

/-! ### Part A. The state itself is not small -/

section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {α β m C κ : ℝ} {B B₀ : (Fin (n + 1) → ℝ) → W →L[ℝ] W} {φ : (Fin (n + 1) → ℝ) → W} {φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}

/-- A sum over the field values is continuous in the size. -/
theorem slice_cont {k : Set (Fin n → ℝ)} (kc : IsCompact k) {g : (Fin (n + 1) → ℝ) → ℝ} (cg : Continuous g) : Continuous fun a => ∫ f in k, g (join a f) :=
  continuous_parametric_integral_of_continuous (f := fun a f => g (join a f)) (cg.comp (by fun_prop : Continuous fun p : ℝ × (Fin n → ℝ) => join p.1 p.2)) kc

/-- The energy at a point, by the slopes of `⟪φ, φ₁⟫` and the state itself. -/
theorem balance_point {b l : ℝ} (l0 : 0 < l) {q : Fin (n + 1) → ℝ} (F : Firm α β m C B B₀) (hq : q 0 ∈ Icc α β) (h : Holds κ B φ φ₂ 0 q) (top : ∀ u, ⟪u, B q u⟫_ℝ ≤ b * ‖u‖ ^ 2) :
    dens κ B φ φ₁ q - κ ^ 2 * ∑ x : Fin n, (⟪φ q, φ₂ x.succ x.succ q⟫_ℝ + ⟪φ₁ x.succ q, φ₁ x.succ q⟫_ℝ) ≤ κ ^ 2 * (⟪φ q, φ₂ 0 0 q⟫_ℝ + ⟪φ₁ 0 q, φ₁ 0 q⟫_ℝ) + (n * l + 2 * b) * ‖φ q‖ ^ 2 + l⁻¹ * ∑ x : Fin n, dens κ B (fun q => κ • φ₁ x.succ q) (fun i q => κ • φ₂ i x.succ q) q := by
  have e := congrArg (fun z => ⟪φ q, z⟫_ℝ) h
  simp only [inner_smul_right, inner_sub_right, add_zero, inner_sum] at e
  have t1 := top (φ q)
  have each : ∀ x : Fin n, -(2 * κ ^ 2 * ⟪φ q, φ₂ x.succ x.succ q⟫_ℝ) ≤ l * ‖φ q‖ ^ 2 + l⁻¹ * dens κ B (fun q => κ • φ₁ x.succ q) (fun i q => κ • φ₂ i x.succ q) q := fun x => by
    have p1 : κ ^ 2 * ‖κ • φ₂ x.succ x.succ q‖ ^ 2 ≤ dens κ B (fun q => κ • φ₁ x.succ q) (fun i q => κ • φ₂ i x.succ q) q := by
      have := (mul_nonneg F.low.le (sq_nonneg _)).trans (F.pos q hq (κ • φ₁ x.succ q))
      have s := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => ‖κ • φ₂ i x.succ q‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x.succ)) (sq_nonneg κ)
      unfold dens
      linarith
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at p1
    have p2 := mul_le_mul_of_nonneg_left p1 (inv_pos.mpr l0).le
    have cs := neg_le_of_abs_le (abs_real_inner_le_norm (φ q) (φ₂ x.succ x.succ q))
    have y : 2 * κ ^ 2 * (‖φ q‖ * ‖φ₂ x.succ x.succ q‖) ≤ l * ‖φ q‖ ^ 2 + l⁻¹ * (κ ^ 2 * (κ ^ 2 * ‖φ₂ x.succ x.succ q‖ ^ 2)) := by
      have s : 0 ≤ l⁻¹ * (l * ‖φ q‖ - κ ^ 2 * ‖φ₂ x.succ x.succ q‖) ^ 2 := by positivity
      have s' : l⁻¹ * (l * ‖φ q‖ - κ ^ 2 * ‖φ₂ x.succ x.succ q‖) ^ 2 = l * ‖φ q‖ ^ 2 - 2 * κ ^ 2 * (‖φ q‖ * ‖φ₂ x.succ x.succ q‖) + l⁻¹ * (κ ^ 2 * (κ ^ 2 * ‖φ₂ x.succ x.succ q‖ ^ 2)) := by field_simp; ring
      linarith
    have k2 := mul_le_mul_of_nonneg_left cs (by positivity : 0 ≤ 2 * κ ^ 2)
    linarith
  have all := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => each x
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at all
  have d : dens κ B φ φ₁ q = κ ^ 2 * (‖φ₁ 0 q‖ ^ 2 + ∑ x : Fin n, ‖φ₁ x.succ q‖ ^ 2) + ⟪φ q, B q (φ q)⟫_ℝ := by rw [dens, Fin.sum_univ_succ]
  simp only [d, real_inner_self_eq_norm_sq, Finset.sum_add_distrib]
  linarith

/-- The state times its slope in the size. -/
noncomputable def flux (κ : ℝ) (φ : (Fin (n + 1) → ℝ) → W) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (q : Fin (n + 1) → ℝ) : ℝ := κ ^ 2 * ⟪φ q, φ₁ 0 q⟫_ℝ

/-- The slope of this product. -/
noncomputable def flux₁ (κ : ℝ) (φ : (Fin (n + 1) → ℝ) → W) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (q : Fin (n + 1) → ℝ) : ℝ := κ ^ 2 * (⟪φ q, φ₂ 0 0 q⟫_ℝ + ⟪φ₁ 0 q, φ₁ 0 q⟫_ℝ)

/-- This product is continuous. -/
theorem flux_cont (t : Twice φ φ₁ φ₂) : Continuous (flux κ φ φ₁) := by
  have := t.cont
  have := t.cont₁ 0
  unfold flux
  fun_prop

/-- The slope of this product is continuous. -/
theorem flux₁_cont (t : Twice φ φ₁ φ₂) : Continuous (flux₁ κ φ φ₁ φ₂) := by
  have := t.cont
  have := t.cont₁ 0
  have := t.cont₂ 0 0
  unfold flux₁
  fun_prop

/-- **The energy at a size, by the weight of the state.** What is left is a slope in the size and a small part of the energy of the slopes. -/
theorem balance (F : Firm α β m C B B₀) (t : Twice φ φ₁ φ₂) {k : Set (Fin n → ℝ)} (kc : IsCompact k) {a b l : ℝ} (ha : a ∈ Icc α β) (h : ∀ f, Holds κ B φ φ₂ 0 (join a f)) (out : ∀ f ∉ k, φ (join a f) = 0) (l0 : 0 < l) (top : ∀ f ∈ k, ∀ u, ⟪u, B (join a f) u⟫_ℝ ≤ b * ‖u‖ ^ 2) :
    ∫ f in k, dens κ B φ φ₁ (join a f) ≤ (∫ f in k, flux₁ κ φ φ₁ φ₂ (join a f)) + (n * l + 2 * b) * (∫ f in k, ‖φ (join a f)‖ ^ 2) + l⁻¹ * ∑ x : Fin n, ∫ f in k, dens κ B (fun q => κ • φ₁ x.succ q) (fun i q => κ • φ₂ i x.succ q) (join a f) := by
  have cφ := t.cont
  have c₁ := t.cont₁
  have I : ∀ {g : (Fin (n + 1) → ℝ) → ℝ}, Continuous g → IntegrableOn (fun f => g (join a f)) k := fun cg => (by fun_prop : Continuous fun f => _).continuousOn.integrableOn_compact kc
  have g2 : ∀ x : Fin n, Continuous fun q => ⟪φ q, φ₂ x.succ x.succ q⟫_ℝ + ⟪φ₁ x.succ q, φ₁ x.succ q⟫_ℝ := fun x => by
    have := t.cont₂ x.succ x.succ
    fun_prop
  have none : ∀ x : Fin n, ∫ f in k, (⟪φ (join a f), φ₂ x.succ x.succ (join a f)⟫_ℝ + ⟪φ₁ x.succ (join a f), φ₁ x.succ (join a f)⟫_ℝ) = 0 := fun x =>
    place_none kc (x := x) (g := fun q => ⟪φ q, φ₁ x.succ q⟫_ℝ) (by fun_prop) (g2 x) (fun q => by simpa only [zero_smul, add_zero] using (t.slope x.succ q).inner ℝ (t.slope₁ x.succ x.succ q)) fun f hf => by
      show ⟪φ (join a f), _⟫_ℝ = 0
      rw [out f hf, inner_zero_left]
  have cJ : ∀ x : Fin n, Continuous (dens κ B (fun q => κ • φ₁ x.succ q) fun i q => κ • φ₂ i x.succ q) := fun x => dens_cont F.cont ((c₁ _).const_smul κ) fun i => (t.cont₂ i _).const_smul κ
  have i1 := I (dens_cont (κ := κ) F.cont cφ c₁)
  have i2 : IntegrableOn (fun f => κ ^ 2 * ∑ x : Fin n, (⟪φ (join a f), φ₂ x.succ x.succ (join a f)⟫_ℝ + ⟪φ₁ x.succ (join a f), φ₁ x.succ (join a f)⟫_ℝ)) k := (integrable_finset_sum _ fun x _ => I (g2 x)).const_mul _
  have i3 := I (flux₁_cont (κ := κ) t)
  have i4 : IntegrableOn (fun f => (n * l + 2 * b) * ‖φ (join a f)‖ ^ 2) k := (I (g := fun q => ‖φ q‖ ^ 2) (by fun_prop)).const_mul _
  have i5 : IntegrableOn (fun f => l⁻¹ * ∑ x : Fin n, dens κ B (fun q => κ • φ₁ x.succ q) (fun i q => κ • φ₂ i x.succ q) (join a f)) k := (integrable_finset_sum _ fun x _ => I (cJ x)).const_mul _
  have le := setIntegral_mono_on (i1.sub i2) ((i3.add i4).add i5) kc.measurableSet fun f hf => balance_point (q := join a f) (φ₁ := φ₁) l0 F ha (h f) (top f hf)
  have e1 := integral_sub i1 i2
  have e2 := integral_add (i3.add i4) i5
  have e3 := integral_add i3 i4
  simp only [Pi.add_apply, Pi.sub_apply] at le e1 e2 e3
  rw [integral_const_mul, integral_finset_sum _ fun x _ => I (g2 x)] at e1
  simp only [none, Finset.sum_const_zero, mul_zero, sub_zero] at e1
  rw [integral_const_mul, integral_finset_sum _ fun x _ => I (cJ x)] at e2
  rw [integral_const_mul] at e3
  rw [e3] at e2
  exact (e1.symm.le.trans le).trans e2.le

/-- The product of the state and its slope is small against the energy. -/
theorem flux_small (F : Firm α β m C B B₀) (κ0 : 0 < κ) {q : Fin (n + 1) → ℝ} (hq : q 0 ∈ Icc α β) : |flux κ φ φ₁ q| ≤ κ * (1 + m⁻¹) * dens κ B φ φ₁ q := by
  have w := weight_le (φ := φ) F κ φ₁ hq
  have cs := abs_real_inner_le_norm (φ q) (φ₁ 0 q)
  have p1 : κ ^ 2 * ‖φ₁ 0 q‖ ^ 2 ≤ dens κ B φ φ₁ q := by
    have := (mul_nonneg F.low.le (sq_nonneg _)).trans (F.pos q hq (φ q))
    have s := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => ‖φ₁ i q‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)) (sq_nonneg κ)
    unfold dens
    linarith
  have y : κ * (‖φ q‖ * ‖φ₁ 0 q‖) ≤ ‖φ q‖ ^ 2 + κ ^ 2 * ‖φ₁ 0 q‖ ^ 2 := by nlinarith [sq_nonneg (‖φ q‖ - κ * ‖φ₁ 0 q‖), sq_nonneg (‖φ q‖), sq_nonneg (κ * ‖φ₁ 0 q‖)]
  rw [flux, abs_mul, abs_of_pos (by positivity : 0 < κ ^ 2)]
  calc κ ^ 2 * |⟪φ q, φ₁ 0 q⟫_ℝ| ≤ κ * (κ * (‖φ q‖ * ‖φ₁ 0 q‖)) := by rw [sq, mul_assoc]; gcongr
    _ ≤ κ * (m⁻¹ * dens κ B φ φ₁ q + dens κ B φ φ₁ q) := mul_le_mul_of_nonneg_left (y.trans (add_le_add w p1)) κ0.le
    _ = _ := by ring

/-- The state and its slopes at a point, without the potential. -/
noncomputable def full (κ : ℝ) (φ : (Fin (n + 1) → ℝ) → W) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (q : Fin (n + 1) → ℝ) : ℝ := κ ^ 2 * ∑ i, ‖φ₁ i q‖ ^ 2 + ‖φ q‖ ^ 2

omit [InnerProductSpace ℝ W] in
theorem full_cont (c : Continuous φ) (c₁ : ∀ i, Continuous (φ₁ i)) : Continuous (full κ φ φ₁) :=
  (continuous_const.mul (continuous_finset_sum _ fun i _ => (c₁ i).norm.pow 2)).add (c.norm.pow 2)

/-- What is continuous can be added up over a closed and bounded set of field values. -/
theorem adds {k : Set (Fin n → ℝ)} (kc : IsCompact k) (a : ℝ) {g : (Fin (n + 1) → ℝ) → ℝ} (cg : Continuous g) : IntegrableOn (fun f => g (join a f)) k :=
  (by fun_prop : Continuous fun f => g (join a f)).continuousOn.integrableOn_compact kc

/-- The state and its slopes are at most a fixed number times the energy. -/
theorem full_le (F : Firm α β m C B B₀) (t : Twice φ φ₁ φ₂) {k : Set (Fin n → ℝ)} (kc : IsCompact k) {a : ℝ} (ha : a ∈ Icc α β) : ∫ f in k, full κ φ φ₁ (join a f) ≤ (1 + m⁻¹) * ∫ f in k, dens κ B φ φ₁ (join a f) := by
  rw [← integral_const_mul]
  refine integral_mono (adds kc a (full_cont t.cont t.cont₁)) ((adds kc a (dens_cont F.cont t.cont t.cont₁)).const_mul _) fun f => ?_
  have p1 := weight_le (φ := φ) F κ φ₁ (q := join a f) ha
  have p2 := (mul_nonneg F.low.le (sq_nonneg _)).trans (F.pos (join a f) ha (φ (join a f)))
  show κ ^ 2 * ∑ i, ‖φ₁ i (join a f)‖ ^ 2 + ‖φ (join a f)‖ ^ 2 ≤ (1 + m⁻¹) * dens κ B φ φ₁ (join a f)
  have p3 : κ ^ 2 * ∑ i, ‖φ₁ i (join a f)‖ ^ 2 ≤ dens κ B φ φ₁ (join a f) := by unfold dens; linarith
  linarith

/-- The energy of the slopes along the field, for a slope in the direction `x`. -/
noncomputable def second (κ : ℝ) (B : (Fin (n + 1) → ℝ) → W →L[ℝ] W) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (x : Fin n) : (Fin (n + 1) → ℝ) → ℝ := dens κ B (fun q => κ • φ₁ x.succ q) fun i q => κ • φ₂ i x.succ q

/-- This energy is continuous. -/
theorem second_cont (F : Firm α β m C B B₀) (t : Twice φ φ₁ φ₂) (x : Fin n) : Continuous (second κ B φ₁ φ₂ x) := dens_cont F.cont ((t.cont₁ _).const_smul κ) fun i => (t.cont₂ i _).const_smul κ

/-- **The energy of the slopes at the first size,** from the bound on the momenta there. -/
theorem second_start (F : Firm α β m C B B₀) (t : Twice φ φ₁ φ₂) {k : Set (Fin n → ℝ)} (kc : IsCompact k) {a₀ b P : ℝ} (h₀ : a₀ ∈ Icc α β) (b0 : 0 ≤ b) (top : ∀ f ∈ k, ∀ u, ⟪u, B (join a₀ f) u⟫_ℝ ≤ b * ‖u‖ ^ 2)
    (mom : ∑ x : Fin n, ∫ f in k, κ ^ 4 * ∑ i, ‖φ₂ i x.succ (join a₀ f)‖ ^ 2 ≤ P ^ 2 * ∫ f in k, full κ φ φ₁ (join a₀ f)) :
    ∑ x : Fin n, ∫ f in k, second κ B φ₁ φ₂ x (join a₀ f) ≤ (P ^ 2 * (1 + m⁻¹) + b) * ∫ f in k, dens κ B φ φ₁ (join a₀ f) := by
  have c₁ := t.cont₁
  have cS : ∀ x : Fin n, Continuous fun q => κ ^ 4 * ∑ i, ‖φ₂ i x.succ q‖ ^ 2 := fun x => continuous_const.mul (continuous_finset_sum _ fun i _ => (t.cont₂ i x.succ).norm.pow 2)
  have cT : ∀ x : Fin n, Continuous fun q => κ ^ 2 * ‖φ₁ x.succ q‖ ^ 2 := fun x => continuous_const.mul ((c₁ x.succ).norm.pow 2)
  have cD : Continuous (dens κ B φ φ₁) := dens_cont F.cont t.cont c₁
  have iT : ∀ x : Fin n, IntegrableOn (fun f => κ ^ 2 * ‖φ₁ x.succ (join a₀ f)‖ ^ 2) k := fun x => adds kc a₀ (g := fun q => κ ^ 2 * ‖φ₁ x.succ q‖ ^ 2) (cT x)
  have iD : IntegrableOn (fun f => dens κ B φ φ₁ (join a₀ f)) k := adds kc a₀ cD
  have iU : IntegrableOn (fun f => ∑ x : Fin n, κ ^ 2 * ‖φ₁ x.succ (join a₀ f)‖ ^ 2) k := integrable_finset_sum _ fun x _ => iT x
  have iS : ∀ x : Fin n, IntegrableOn (fun f => κ ^ 4 * ∑ i, ‖φ₂ i x.succ (join a₀ f)‖ ^ 2) k := fun x => adds kc a₀ (g := fun q => κ ^ 4 * ∑ i, ‖φ₂ i x.succ q‖ ^ 2) (cS x)
  have each : ∀ x : Fin n, ∫ f in k, second κ B φ₁ φ₂ x (join a₀ f) ≤ (∫ f in k, κ ^ 4 * ∑ i, ‖φ₂ i x.succ (join a₀ f)‖ ^ 2) + b * ∫ f in k, κ ^ 2 * ‖φ₁ x.succ (join a₀ f)‖ ^ 2 := fun x => by
    rw [← integral_const_mul, ← integral_add (iS x) ((iT x).const_mul b)]
    refine setIntegral_mono_on (adds kc a₀ (second_cont F t x)) ((iS x).add ((iT x).const_mul b)) kc.measurableSet fun f hf => ?_
    have := top f hf (κ • φ₁ x.succ (join a₀ f))
    simp only [second, dens, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum] at this ⊢
    linarith
  have sum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => each x
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← integral_finset_sum _ fun x _ => iT x] at sum
  have le : ∫ f in k, ∑ x : Fin n, κ ^ 2 * ‖φ₁ x.succ (join a₀ f)‖ ^ 2 ≤ ∫ f in k, dens κ B φ φ₁ (join a₀ f) := by
    refine integral_mono iU iD fun f => ?_
    have p2 := (mul_nonneg F.low.le (sq_nonneg _)).trans (F.pos (join a₀ f) h₀ (φ (join a₀ f)))
    have p3 : 0 ≤ κ ^ 2 * ‖φ₁ 0 (join a₀ f)‖ ^ 2 := by positivity
    simp only [dens, Fin.sum_univ_succ, ← Finset.mul_sum]
    linarith
  have l1 := mul_le_mul_of_nonneg_left le b0
  have l2 := mom.trans (mul_le_mul_of_nonneg_left (full_le F t kc h₀) (sq_nonneg P))
  linarith

/-- The bounds of a state that solves the equation, in one place. `k` is the ball of the radius `r + 1`. -/
structure Good (α β m C κ r M b : ℝ) (B B₀ : (Fin (n + 1) → ℝ) → W →L[ℝ] W) (φ : (Fin (n + 1) → ℝ) → W) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) : Prop where
  pos : 0 < κ
  firm : Firm α β m C B B₀
  twice : Twice φ φ₁ φ₂
  holds : ∀ q, q 0 ∈ Icc α β → Holds κ B φ φ₂ 0 q
  out : ∀ a ∈ Icc α β, ∀ f ∉ Metric.closedBall (0 : Fin n → ℝ) r, φ (join a f) = 0 ∧ ∀ i, φ₁ i (join a f) = 0
  lip : ∀ x : Fin n, ∀ a ∈ Icc α β, ∀ f ∈ Metric.closedBall (0 : Fin n → ℝ) (r + 1), ∀ h : ℝ, |h| ≤ 1 → ‖B (join a f + h • along x.succ) - B (join a f)‖ ≤ M * |h|
  top : ∀ a ∈ Icc α β, ∀ f ∈ Metric.closedBall (0 : Fin n → ℝ) (r + 1), ∀ u, ⟪u, B (join a f) u⟫_ℝ ≤ b * ‖u‖ ^ 2

section
variable {r M b : ℝ}

/-- The state is zero outside the larger ball too. -/
theorem Good.far (g : Good α β m C κ r M b B B₀ φ φ₁ φ₂) {a : ℝ} (ha : a ∈ Icc α β) {f : Fin n → ℝ} (hf : f ∉ Metric.closedBall (0 : Fin n → ℝ) (r + 1)) : φ (join a f) = 0 ∧ ∀ i, φ₁ i (join a f) = 0 :=
  g.out a ha f fun hr => hf (Metric.closedBall_subset_closedBall (by linarith) hr)

/-- The energy at one size is at most a fixed number times the energy at another. -/
theorem Good.energy (g : Good α β m C κ r M b B B₀ φ φ₁ φ₂) {a c : ℝ} (ha : a ∈ Icc α β) (hc : c ∈ Icc α β) :
    ∫ f in Metric.closedBall 0 (r + 1), dens κ B φ φ₁ (join c f) ≤ Real.exp ((C + 1) * (β - α)) * ∫ f in Metric.closedBall 0 (r + 1), dens κ B φ φ₁ (join a f) := by
  simpa using plain g.firm g.pos g.twice (S := fun _ => 0) continuous_const (isCompact_closedBall _ _) g.holds (fun a ha f hf => (g.far ha hf).2 0) le_rfl (by simp) ha hc

/-- **The energy of the slopes at every size,** from the bound on the momenta at the first size. -/
theorem Good.seconds [CompleteSpace W] (g : Good α β m C κ r M b B B₀ φ φ₁ φ₂) {a₀ a P : ℝ} (h₀ : a₀ ∈ Icc α β) (ha : a ∈ Icc α β) (b0 : 0 ≤ b) (mom : ∑ x : Fin n, ∫ f in Metric.closedBall 0 (r + 1), κ ^ 4 * ∑ i, ‖φ₂ i x.succ (join a₀ f)‖ ^ 2 ≤ P ^ 2 * ∫ f in Metric.closedBall 0 (r + 1), full κ φ φ₁ (join a₀ f)) :
    ∑ x : Fin n, ∫ f in Metric.closedBall 0 (r + 1), second κ B φ₁ φ₂ x (join a f) ≤ Real.exp ((C + 1) * (β - α)) * (P ^ 2 * (1 + m⁻¹) + b + n * (M ^ 2 * (m⁻¹ * Real.exp ((C + 1) * (β - α))))) * ∫ f in Metric.closedBall 0 (r + 1), dens κ B φ φ₁ (join a₀ f) := by
  have st := second_start g.firm g.twice (isCompact_closedBall _ _) h₀ b0 (g.top a₀ h₀) mom
  have sum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => slopes g.firm g.pos g.twice g.holds g.out x (g.lip x) h₀ ha
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  refine sum.trans ?_
  rw [mul_assoc (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  unfold second at st
  linarith
end

/-- The sum of the products of the state and its slope is small against the energy. -/
theorem flux_sum (F : Firm α β m C B B₀) (κ0 : 0 < κ) (t : Twice φ φ₁ φ₂) {k : Set (Fin n → ℝ)} (kc : IsCompact k) {a : ℝ} (ha : a ∈ Icc α β) : |∫ f in k, flux κ φ φ₁ (join a f)| ≤ κ * (1 + m⁻¹) * ∫ f in k, dens κ B φ φ₁ (join a f) := by
  have iD := adds kc a (g := dens κ B φ φ₁) (dens_cont F.cont t.cont t.cont₁)
  have iF := adds kc a (g := fun q => |flux κ φ φ₁ q|) (flux_cont t).abs
  rw [← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono iF (iD.const_mul (κ * (1 + m⁻¹))) fun f => flux_small F κ0 (q := join a f) ha)

/-- **The balance, added up over the sizes between `α'` and `β'`.** -/
theorem balanced {k : Set (Fin n → ℝ)} (kc : IsCompact k) (t : Twice φ φ₁ φ₂) {α' β' e c d : ℝ} (w : α' ≤ β') (bal : ∀ a ∈ Icc α' β', e ≤ (∫ f in k, flux₁ κ φ φ₁ φ₂ (join a f)) + c * ∫ f in k, ‖φ (join a f)‖ ^ 2) (e1 : |∫ f in k, flux κ φ φ₁ (join α' f)| ≤ d) (e2 : |∫ f in k, flux κ φ φ₁ (join β' f)| ≤ d) :
    (β' - α') * e ≤ 2 * d + c * ∫ a in α'..β', ∫ f in k, ‖φ (join a f)‖ ^ 2 := by
  have cF := slice_cont kc (flux₁_cont (κ := κ) t)
  have cX := slice_cont (k := k) kc (g := fun q => ‖φ q‖ ^ 2) (t.cont.norm.pow 2)
  have cY : Continuous fun a => c * ∫ f in k, ‖φ (join a f)‖ ^ 2 := continuous_const.mul cX
  have int := intervalIntegral.integral_mono_on w (_root_.intervalIntegrable_const : IntervalIntegrable (fun _ => e) volume α' β') ((cF.add cY).intervalIntegrable α' β') bal
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (cF.intervalIntegrable _ _) (cY.intervalIntegrable _ _), intervalIntegral.integral_const_mul, smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => sum_slope kc (flux_cont (κ := κ) t) (flux₁_cont t) (fun q => by
      have := ((t.slope 0 q).inner ℝ (t.slope₁ 0 0 q)).const_mul (κ ^ 2)
      simpa only [zero_smul, add_zero] using this) a) (cF.intervalIntegrable _ _)] at int
  linarith [(abs_le.mp e1).1, (abs_le.mp e2).2]

/-- **The state at every size is at most a fixed number times what it is between the sizes `α'` and `β'`.** The numbers `L` and `κ₁` depend only on the bounds. They do not depend on `κ` and not on the state. -/
theorem held [CompleteSpace W] {α' β' r M b P : ℝ} (hα : α ≤ α') (w : α' < β') (hβ : β' ≤ β) (m0 : 0 < m) (b0 : 0 ≤ b) : ∃ L κ₁ : ℝ, 0 ≤ L ∧ 0 < κ₁ ∧ ∀ (κ : ℝ) (B B₀ : (Fin (n + 1) → ℝ) → W →L[ℝ] W) (φ : (Fin (n + 1) → ℝ) → W) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W),
    κ ≤ κ₁ → Good α β m C κ r M b B B₀ φ φ₁ φ₂ → ∀ a₀ ∈ Icc α β, (∑ x : Fin n, ∫ f in Metric.closedBall 0 (r + 1), κ ^ 4 * ∑ i, ‖φ₂ i x.succ (join a₀ f)‖ ^ 2 ≤ P ^ 2 * ∫ f in Metric.closedBall 0 (r + 1), full κ φ φ₁ (join a₀ f)) →
    ∀ a ∈ Icc α β, ∫ f in Metric.closedBall 0 (r + 1), full κ φ φ₁ (join a f) ≤ L * ∫ a in α'..β', ∫ f in Metric.closedBall 0 (r + 1), ‖φ (join a f)‖ ^ 2 := by
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp ((C + 1) * (β - α)) := ⟨_, rfl⟩
  have X0 : 0 < X := hX ▸ Real.exp_pos _
  obtain ⟨A, hA⟩ : ∃ A, A = X * (P ^ 2 * (1 + m⁻¹) + b + n * (M ^ 2 * (m⁻¹ * X))) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨l, hl⟩ : ∃ l, l = 4 * X * A + 1 := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  have w0 : 0 < β' - α' := sub_pos.mpr w
  have small : l⁻¹ * A ≤ X⁻¹ / 4 := by
    rw [← div_eq_inv_mul, div_le_div_iff₀ l0 (by norm_num), hl, mul_add, mul_one, show X⁻¹ * (4 * X * A) = A * 4 by field_simp]
    linarith [inv_pos.mpr X0]
  refine ⟨(1 + m⁻¹) * X * (2 * (n * l + 2 * b) * X / (β' - α')), (β' - α') * X⁻¹ / (8 * (1 + m⁻¹) * X), by positivity, by positivity, fun κ B B₀ φ φ₁ φ₂ κ1 g a₀ h₀ mom a ha => ?_⟩
  rw [le_div_iff₀ (by positivity)] at κ1
  have κ0 := g.pos
  have kc : IsCompact (Metric.closedBall (0 : Fin n → ℝ) (r + 1)) := isCompact_closedBall _ _
  have EE := fun {a c : ℝ} (ha : a ∈ Icc α β) (hc : c ∈ Icc α β) => g.energy ha hc
  have all := fun {a : ℝ} (ha : a ∈ Icc α β) => g.seconds h₀ ha b0 mom
  have wh := fun {a : ℝ} (ha : a ∈ Icc α β) => full_le (κ := κ) g.firm g.twice kc ha
  simp only [← hX] at EE all
  simp only [← hA] at all
  have E0 : 0 ≤ ∫ f in Metric.closedBall 0 (r + 1), dens κ B φ φ₁ (join a₀ f) := integral_nonneg fun f => dens_low g.firm φ φ₁ h₀
  obtain ⟨e₀, he⟩ : ∃ e₀, e₀ = ∫ f in Metric.closedBall 0 (r + 1), dens κ B φ φ₁ (join a₀ f) := ⟨_, rfl⟩
  rw [← he] at E0
  simp only [← he] at all
  have sub : ∀ a ∈ Icc α' β', a ∈ Icc α β := fun a ha => ⟨hα.trans ha.1, ha.2.trans hβ⟩
  have bal : ∀ a ∈ Icc α' β', X⁻¹ * e₀ * (3 / 4) ≤ (∫ f in Metric.closedBall 0 (r + 1), flux₁ κ φ φ₁ φ₂ (join a f)) + (n * l + 2 * b) * ∫ f in Metric.closedBall 0 (r + 1), ‖φ (join a f)‖ ^ 2 := fun a ha => by
    have b1 := balance g.firm g.twice kc (sub a ha) (fun f => g.holds _ (sub a ha)) (fun f hf => (g.far (sub a ha) hf).1) l0 (g.top a (sub a ha))
    have b2 := mul_le_mul_of_nonneg_left (all (sub a ha)) (inv_pos.mpr l0).le
    have b3 := mul_le_mul_of_nonneg_right small E0
    have b4 : X⁻¹ * e₀ ≤ ∫ f in Metric.closedBall 0 (r + 1), dens κ B φ φ₁ (join a f) := by
      rw [inv_mul_le_iff₀ X0, he]
      exact EE (sub a ha) h₀
    unfold second at b2
    linarith
  have ends : ∀ a ∈ Icc α β, |∫ f in Metric.closedBall 0 (r + 1), flux κ φ φ₁ (join a f)| ≤ (β' - α') * X⁻¹ / 8 * e₀ := fun a ha => by
    have s1 := flux_sum g.firm κ0 g.twice kc ha
    have s2 := mul_le_mul_of_nonneg_left (EE h₀ ha) (by positivity : 0 ≤ κ * (1 + m⁻¹))
    have s3 := mul_le_mul_of_nonneg_right κ1 E0
    rw [← he] at s2
    linarith
  have sum := balanced kc g.twice w.le bal (ends α' (sub _ ⟨le_rfl, w.le⟩)) (ends β' (sub _ ⟨w.le, le_rfl⟩))
  have fin : e₀ ≤ 2 * (n * l + 2 * b) * X / (β' - α') * ∫ a in α'..β', ∫ f in Metric.closedBall 0 (r + 1), ‖φ (join a f)‖ ^ 2 := by
    have : (β' - α') * X⁻¹ * e₀ ≤ 2 * (n * l + 2 * b) * ∫ a in α'..β', ∫ f in Metric.closedBall 0 (r + 1), ‖φ (join a f)‖ ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ X / (β' - α'))
    calc e₀ = X / (β' - α') * ((β' - α') * X⁻¹ * e₀) := by field_simp
      _ ≤ _ := this
      _ = _ := by ring
  have up := EE h₀ ha
  rw [← he] at up
  have last := (wh ha).trans (mul_le_mul_of_nonneg_left (up.trans (mul_le_mul_of_nonneg_left fin X0.le)) (by positivity))
  refine last.trans_eq ?_
  ring
end

#print axioms slice_cont
#print axioms balance_point
#print axioms flux_cont
#print axioms flux₁_cont
#print axioms balance
#print axioms flux_small
#print axioms full_cont
#print axioms adds
#print axioms full_le
#print axioms second_cont
#print axioms second_start
#print axioms Good.far
#print axioms Good.energy
#print axioms Good.seconds
#print axioms flux_sum
#print axioms balanced
#print axioms held
end Fieldbalance
