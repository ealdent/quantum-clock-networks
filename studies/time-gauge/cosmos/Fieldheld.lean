import Fieldlocal

/- **The balance of the energy with the weight of a ball.**

The two parts of the energy of a state, that of the slopes and that of the state itself, are compared in a ball of field values. The state is multiplied by a weight that is zero at the edge of the ball (`bump`), so nothing is asked of the state outside.

**What is proved.** The slopes of the weight have one more factor `κ`, so what they bring is small if `κ` is small (`edge`, `weighed`, `through`). If the energy in the ball is bounded above and below by a number `e` at every size between `α` and `β`, and the energy of its slopes is bounded above, then for small `κ` the sum of `‖φ‖ ^ 2` over the ball and over the sizes between `α'` and `β'` is at least a fixed part of `e` (`closing`). `Near.up`, `Near.keeps` and `Near.seconds` give these three bounds from what is known at one size.

**What this does not show.** The potential is an arbitrary one that satisfies the conditions in `Near`; the equation with its potential is put in in `Fieldwide`. No good values of the numbers are given. -/
namespace Fieldheld
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Fieldenergy Fieldslopes Fieldbalance Fieldlocal

variable {n : ℕ}

/-! ### Part A. The balance with a weight -/

/-- The slope of the weight of a ball along the field at the place `x`. -/
noncomputable def lean (r : ℝ) (x : Fin n) (f : Fin n → ℝ) : ℝ := -(4 * (max (r ^ 2 - ∑ y, f y ^ 2) 0 * f x))

/-- This slope is continuous. -/
@[fun_prop] theorem lean_cont (r : ℝ) (x : Fin n) : Continuous (lean r x) := by unfold lean; fun_prop

/-- All field values of a point. -/
def part (q : Fin (n + 1) → ℝ) : Fin n → ℝ := fun x => q x.succ

/-- The field values of a point are continuous in the point. -/
@[fun_prop] theorem part_cont : Continuous (part (n := n)) := by unfold part; fun_prop

/-- The field values of `join a f` are `f`. -/
@[simp] theorem part_join (a : ℝ) (f : Fin n → ℝ) : part (join a f) = f := rfl

/-- The slope of the weight along the field at the place `x`. -/
theorem weight_place (r : ℝ) (x : Fin n) : Slope (along x.succ) (fun q => bump r (part q)) fun q => lean r x (part q) := fun q => by
  have e : ∀ q : Fin (n + 1) → ℝ, cone (0 : Fin n → ℝ) 0 0 r q = bump r (part q) := fun q => by simp [cone, bump, part]
  have e' : cone₁ (0 : Fin n → ℝ) 0 0 r x.succ q = lean r x (part q) := by simp [cone₁, lean, part]; ring
  have := (cone_cut (0 : Fin n → ℝ) 0 0 r).slope x.succ q
  simpa only [e, e'] using this

/-- The weight does not depend on the size. -/
theorem weight_size (r : ℝ) : Slope (along 0) (fun q : Fin (n + 1) → ℝ => bump r (part q)) fun _ => 0 := fun q => by
  have e : ∀ q : Fin (n + 1) → ℝ, cone (0 : Fin n → ℝ) 0 0 r q = bump r (part q) := fun q => by simp [cone, bump, part]
  have e' : cone₁ (0 : Fin n → ℝ) 0 0 r 0 q = 0 := by simp [cone₁]
  have := (cone_cut (0 : Fin n → ℝ) 0 0 r).slope 0 q
  simpa only [e, e'] using this

/-- The slope of the weight is bounded in the ball. -/
theorem lean_le {r : ℝ} (r0 : 0 ≤ r) (x : Fin n) {f : Fin n → ℝ} (hf : f ∈ disc n r) : |lean r x f| ≤ 4 * r ^ 3 := by
  have s0 : 0 ≤ ∑ y, f y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have m : max (r ^ 2 - ∑ y, f y ^ 2) 0 ≤ r ^ 2 := max_le (by linarith) (sq_nonneg r)
  rw [lean, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (le_max_right (r ^ 2 - ∑ y, f y ^ 2) 0)]
  calc 4 * (max (r ^ 2 - ∑ y, f y ^ 2) 0 * |f x|) ≤ 4 * (r ^ 2 * r) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul m (disc_each r0 hf x) (abs_nonneg _) (sq_nonneg r)) (by norm_num)
    _ = 4 * r ^ 3 := by ring

section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {α β m C κ : ℝ} {B B₀ : (Fin (n + 1) → ℝ) → W →L[ℝ] W} {φ : (Fin (n + 1) → ℝ) → W} {φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}

/-- What the slope of the weight brings at a point is small, because it has one more factor `κ`. -/
theorem edge (F : Firm α β m C B B₀) (κ0 : 0 < κ) {r a : ℝ} (r0 : 0 ≤ r) (ha : a ∈ Icc α β) {f : Fin n → ℝ} (hf : f ∈ disc n r) :
    -(κ ^ 2 * ∑ x : Fin n, lean r x f * ⟪φ (join a f), φ₁ x.succ (join a f)⟫_ℝ) ≤ κ * (4 * r ^ 3 * (n * m⁻¹ + 1)) * dens κ B φ φ₁ (join a f) := by
  have w := weight_le (φ := φ) F κ φ₁ (q := join a f) ha
  have d : κ ^ 2 * ∑ x : Fin n, ‖φ₁ x.succ (join a f)‖ ^ 2 ≤ dens κ B φ φ₁ (join a f) := by
    have p := (mul_nonneg F.low.le (sq_nonneg _)).trans (F.pos (join a f) ha (φ (join a f)))
    have z : 0 ≤ κ ^ 2 * ‖φ₁ 0 (join a f)‖ ^ 2 := by positivity
    rw [dens, Fin.sum_univ_succ, mul_add]
    linarith
  have each : ∀ x : Fin n, -(κ ^ 2 * (lean r x f * ⟪φ (join a f), φ₁ x.succ (join a f)⟫_ℝ)) ≤ κ * (4 * r ^ 3) * (‖φ (join a f)‖ ^ 2 + κ ^ 2 * ‖φ₁ x.succ (join a f)‖ ^ 2) := fun x => by
    have a1 : |lean r x f * ⟪φ (join a f), φ₁ x.succ (join a f)⟫_ℝ| ≤ 4 * r ^ 3 * (‖φ (join a f)‖ * ‖φ₁ x.succ (join a f)‖) := by
      rw [abs_mul]
      exact mul_le_mul (lean_le r0 x hf) (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
    have a2 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans a1) (sq_nonneg κ)
    have y : κ * (‖φ (join a f)‖ * ‖φ₁ x.succ (join a f)‖) ≤ ‖φ (join a f)‖ ^ 2 + κ ^ 2 * ‖φ₁ x.succ (join a f)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖φ (join a f)‖ - κ * ‖φ₁ x.succ (join a f)‖), sq_nonneg (‖φ (join a f)‖), sq_nonneg (κ * ‖φ₁ x.succ (join a f)‖)]
    have a3 := mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ κ * (4 * r ^ 3))
    linarith
  have sum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => each x
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at sum
  refine sum.trans ?_
  have b1 := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) n)
  have b2 := mul_le_mul_of_nonneg_left (add_le_add b1 d) (by positivity : 0 ≤ κ * (4 * r ^ 3))
  linarith

/-- The balance at a point, with the weight. -/
theorem weighed_point (F : Firm α β m C B B₀) (κ0 : 0 < κ) {r a b l : ℝ} (r0 : 0 ≤ r) (l0 : 0 < l) (b0 : 0 ≤ b) (ha : a ∈ Icc α β) {f : Fin n → ℝ} (hf : f ∈ disc n r) (h : Holds κ B φ φ₂ 0 (join a f)) (top : ∀ u, ⟪u, B (join a f) u⟫_ℝ ≤ b * ‖u‖ ^ 2) :
    bump r f * dens κ B φ φ₁ (join a f) - κ ^ 2 * ∑ x : Fin n, (lean r x f * ⟪φ (join a f), φ₁ x.succ (join a f)⟫_ℝ + bump r f * (⟪φ (join a f), φ₂ x.succ x.succ (join a f)⟫_ℝ + ⟪φ₁ x.succ (join a f), φ₁ x.succ (join a f)⟫_ℝ))
      ≤ bump r f * flux₁ κ φ φ₁ φ₂ (join a f) + (r ^ 4 * ((n * l + 2 * b) * ‖φ (join a f)‖ ^ 2 + l⁻¹ * ∑ x : Fin n, second κ B φ₁ φ₂ x (join a f)) + κ * (4 * r ^ 3 * (n * m⁻¹ + 1)) * dens κ B φ φ₁ (join a f)) := by
  have p := mul_le_mul_of_nonneg_left (balance_point (q := join a f) (φ₁ := φ₁) l0 F ha h top) (bump_pos r f)
  have e := edge (φ := φ) (φ₁ := φ₁) F κ0 r0 ha hf
  have s0 : 0 ≤ ∑ x : Fin n, second κ B φ₁ φ₂ x (join a f) := Finset.sum_nonneg fun x _ => dens_low F _ _ (q := join a f) ha
  have u := mul_le_mul_of_nonneg_right (bump_up (R := r) f) (by positivity : 0 ≤ (n * l + 2 * b) * ‖φ (join a f)‖ ^ 2 + l⁻¹ * ∑ x : Fin n, second κ B φ₁ φ₂ x (join a f))
  simp only [second] at u ⊢
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold flux₁
  linarith

/-- The slope of `⟪φ, φ₁ x⟫` along the field at the place `x`, with the weight, at a point. -/
noncomputable def single (r : ℝ) (φ : (Fin (n + 1) → ℝ) → W) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (x : Fin n) (q : Fin (n + 1) → ℝ) : ℝ :=
  lean r x (part q) * ⟪φ q, φ₁ x.succ q⟫_ℝ + bump r (part q) * (⟪φ q, φ₂ x.succ x.succ q⟫_ℝ + ⟪φ₁ x.succ q, φ₁ x.succ q⟫_ℝ)

/-- Such a slope is continuous. -/
theorem single_cont (t : Twice φ φ₁ φ₂) (r : ℝ) (x : Fin n) : Continuous (single r φ φ₁ φ₂ x) := by
  have := t.cont
  have := t.cont₂ x.succ x.succ
  have := t.cont₁ x.succ
  unfold single
  fun_prop

/-- Such a slope adds up to nothing. -/
theorem single_none (t : Twice φ φ₁ φ₂) (r a : ℝ) (x : Fin n) : ∫ f in disc n r, single r φ φ₁ φ₂ x (join a f) = 0 := by
  have := t.cont
  have := t.cont₁ x.succ
  refine place_none (disc_compact (n := n) r) (x := x) (g := fun q => bump r (part q) * ⟪φ q, φ₁ x.succ q⟫_ℝ) (by fun_prop) (single_cont t r x) (fun q => ?_) fun f hf => ?_
  · have := (weight_place r x q).mul ((t.slope x.succ q).inner ℝ (t.slope₁ x.succ x.succ q))
    simpa only [zero_smul, add_zero] using this
  · show bump r f * _ = 0
    rw [bump_out hf, zero_mul]

/-- These slopes for all places. -/
noncomputable def turned (r κ : ℝ) (φ : (Fin (n + 1) → ℝ) → W) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (q : Fin (n + 1) → ℝ) : ℝ := κ ^ 2 * ∑ x : Fin n, single r φ φ₁ φ₂ x q

/-- These slopes add up to nothing. -/
theorem turned_none (t : Twice φ φ₁ φ₂) (r κ a : ℝ) : IntegrableOn (fun f => turned r κ φ φ₁ φ₂ (join a f)) (disc n r) ∧ ∫ f in disc n r, turned r κ φ φ₁ φ₂ (join a f) = 0 := by
  have iN : ∀ x : Fin n, IntegrableOn (fun f => single r φ φ₁ φ₂ x (join a f)) (disc n r) := fun x => adds (disc_compact r) a (single_cont t r x)
  simp only [turned]
  refine ⟨(integrable_finset_sum Finset.univ fun x _ => iN x).const_mul (κ ^ 2), ?_⟩
  rw [integral_const_mul, integral_finset_sum _ fun x _ => iN x]
  simp only [single_none t, Finset.sum_const_zero, mul_zero]

/-- **The balance with a weight, added up over the field values.** -/
theorem weighed (F : Firm α β m C B B₀) (κ0 : 0 < κ) (t : Twice φ φ₁ φ₂) {r a b l : ℝ} (r0 : 0 ≤ r) (l0 : 0 < l) (b0 : 0 ≤ b) (ha : a ∈ Icc α β) (h : ∀ f, Holds κ B φ φ₂ 0 (join a f)) (top : ∀ f ∈ disc n r, ∀ u, ⟪u, B (join a f) u⟫_ℝ ≤ b * ‖u‖ ^ 2) :
    ∫ f in disc n r, bump r f * dens κ B φ φ₁ (join a f) ≤ (∫ f in disc n r, bump r f * flux₁ κ φ φ₁ φ₂ (join a f)) + (r ^ 4 * ((n * l + 2 * b) * (∫ f in disc n r, ‖φ (join a f)‖ ^ 2) + l⁻¹ * ∑ x : Fin n, ∫ f in disc n r, second κ B φ₁ φ₂ x (join a f))
      + κ * (4 * r ^ 3 * (n * m⁻¹ + 1)) * ∫ f in disc n r, dens κ B φ φ₁ (join a f)) := by
  have kc := disc_compact (n := n) r
  have cb : Continuous fun q : Fin (n + 1) → ℝ => bump r (part q) := by fun_prop
  have cD : Continuous (dens κ B φ φ₁) := dens_cont F.cont t.cont t.cont₁
  obtain ⟨i3, none⟩ := turned_none (φ := φ) t r κ a
  have iD : IntegrableOn (fun f => dens κ B φ φ₁ (join a f)) (disc n r) := adds kc a cD
  have iX : IntegrableOn (fun f => ‖φ (join a f)‖ ^ 2) (disc n r) := adds kc a (g := fun q => ‖φ q‖ ^ 2) (t.cont.norm.pow 2)
  have iS : ∀ x : Fin n, IntegrableOn (fun f => second κ B φ₁ φ₂ x (join a f)) (disc n r) := fun x => adds kc a (second_cont F t x)
  have i1 : IntegrableOn (fun f => bump r f * dens κ B φ φ₁ (join a f)) (disc n r) := adds kc a (g := fun q => bump r (part q) * dens κ B φ φ₁ q) (cb.mul cD)
  have i2 : IntegrableOn (fun f => bump r f * flux₁ κ φ φ₁ φ₂ (join a f)) (disc n r) := adds kc a (g := fun q => bump r (part q) * flux₁ κ φ φ₁ φ₂ q) (cb.mul (flux₁_cont t))
  have iT : IntegrableOn (fun f => ∑ x : Fin n, second κ B φ₁ φ₂ x (join a f)) (disc n r) := integrable_finset_sum Finset.univ fun x _ => iS x
  have i4 : IntegrableOn (fun f => r ^ 4 * ((n * l + 2 * b) * ‖φ (join a f)‖ ^ 2 + l⁻¹ * ∑ x : Fin n, second κ B φ₁ φ₂ x (join a f))) (disc n r) := ((iX.const_mul (n * l + 2 * b)).add (iT.const_mul l⁻¹)).const_mul (r ^ 4)
  have i5 : IntegrableOn (fun f => κ * (4 * r ^ 3 * (n * m⁻¹ + 1)) * dens κ B φ φ₁ (join a f)) (disc n r) := iD.const_mul (κ * (4 * r ^ 3 * (n * m⁻¹ + 1)))
  have i6 : IntegrableOn (fun f => r ^ 4 * ((n * l + 2 * b) * ‖φ (join a f)‖ ^ 2 + l⁻¹ * ∑ x : Fin n, second κ B φ₁ φ₂ x (join a f)) + κ * (4 * r ^ 3 * (n * m⁻¹ + 1)) * dens κ B φ φ₁ (join a f)) (disc n r) := i4.add i5
  have le : ∫ f in disc n r, (bump r f * dens κ B φ φ₁ (join a f) - turned r κ φ φ₁ φ₂ (join a f)) ≤ ∫ f in disc n r, (bump r f * flux₁ κ φ φ₁ φ₂ (join a f) + (r ^ 4 * ((n * l + 2 * b) * ‖φ (join a f)‖ ^ 2 + l⁻¹ * ∑ x : Fin n, second κ B φ₁ φ₂ x (join a f)) + κ * (4 * r ^ 3 * (n * m⁻¹ + 1)) * dens κ B φ φ₁ (join a f))) :=
    setIntegral_mono_on (i1.sub i3) (i2.add i6) kc.measurableSet fun f hf => weighed_point (φ₁ := φ₁) F κ0 r0 l0 b0 ha hf (h f) (top f hf)
  rwa [integral_sub i1 i3, none, sub_zero, integral_add i2 i6, integral_add i4 i5, integral_const_mul, integral_const_mul, integral_add (iX.const_mul (n * l + 2 * b)) (iT.const_mul l⁻¹), integral_const_mul, integral_const_mul, integral_finset_sum _ fun x _ => iS x] at le

/-- The product of the state and its slope with the weight is small against the energy. -/
theorem ends (F : Firm α β m C B B₀) (κ0 : 0 < κ) (t : Twice φ φ₁ φ₂) {r a : ℝ} (ha : a ∈ Icc α β) : |∫ f in disc n r, bump r f * flux κ φ φ₁ (join a f)| ≤ κ * (r ^ 4 * (1 + m⁻¹)) * ∫ f in disc n r, dens κ B φ φ₁ (join a f) := by
  have kc := disc_compact (n := n) r
  have iD := adds kc a (g := dens κ B φ φ₁) (dens_cont F.cont t.cont t.cont₁)
  have iF := adds kc a (g := fun q => |bump r (part q) * flux κ φ φ₁ q|) (((by fun_prop : Continuous fun q : Fin (n + 1) → ℝ => bump r (part q))).mul (flux_cont t)).abs
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono iF (iD.const_mul (κ * (r ^ 4 * (1 + m⁻¹)))) fun f => ?_)
  show |bump r f * flux κ φ φ₁ (join a f)| ≤ κ * (r ^ 4 * (1 + m⁻¹)) * dens κ B φ φ₁ (join a f)
  rw [abs_mul, abs_of_nonneg (bump_pos r f)]
  have := mul_le_mul (bump_up (R := r) f) (flux_small (φ := φ) (φ₁ := φ₁) F κ0 (q := join a f) ha) (abs_nonneg _) (by positivity)
  linarith

/-- **The balance with a weight, added up over the sizes between `α'` and `β'`.** -/
theorem through (t : Twice φ φ₁ φ₂) {r α' β' e c d : ℝ} (w : α' ≤ β') (bal : ∀ a ∈ Icc α' β', e ≤ (∫ f in disc n r, bump r f * flux₁ κ φ φ₁ φ₂ (join a f)) + c * ∫ f in disc n r, ‖φ (join a f)‖ ^ 2)
    (e1 : |∫ f in disc n r, bump r f * flux κ φ φ₁ (join α' f)| ≤ d) (e2 : |∫ f in disc n r, bump r f * flux κ φ φ₁ (join β' f)| ≤ d) : (β' - α') * e ≤ 2 * d + c * ∫ a in α'..β', ∫ f in disc n r, ‖φ (join a f)‖ ^ 2 := by
  have kc := disc_compact (n := n) r
  have cb : Continuous fun q : Fin (n + 1) → ℝ => bump r (part q) := by fun_prop
  have cf : Continuous fun q => bump r (part q) * flux κ φ φ₁ q := cb.mul (flux_cont t)
  have cf₁ : Continuous fun q => bump r (part q) * flux₁ κ φ φ₁ φ₂ q := cb.mul (flux₁_cont t)
  have cF : Continuous fun a => ∫ f in disc n r, bump r f * flux₁ κ φ φ₁ φ₂ (join a f) := slice_cont kc cf₁
  have cX : Continuous fun a => ∫ f in disc n r, ‖φ (join a f)‖ ^ 2 := slice_cont kc (g := fun q => ‖φ q‖ ^ 2) (t.cont.norm.pow 2)
  have cY : Continuous fun a => c * ∫ f in disc n r, ‖φ (join a f)‖ ^ 2 := continuous_const.mul cX
  have sl : Slope (along 0) (fun q => bump r (part q) * flux κ φ φ₁ q) fun q => bump r (part q) * flux₁ κ φ φ₁ φ₂ q := fun q => by
    have := (weight_size r q).mul (((t.slope 0 q).inner ℝ (t.slope₁ 0 0 q)).const_mul (κ ^ 2))
    simpa only [zero_smul, add_zero, zero_mul, zero_add] using this
  have d' : ∀ a, HasDerivAt (fun a => ∫ f in disc n r, bump r f * flux κ φ φ₁ (join a f)) (∫ f in disc n r, bump r f * flux₁ κ φ φ₁ φ₂ (join a f)) a := fun a => sum_slope kc cf cf₁ sl a
  have int := intervalIntegral.integral_mono_on w (_root_.intervalIntegrable_const : IntervalIntegrable (fun _ => e) volume α' β') ((cF.add cY).intervalIntegrable α' β') bal
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (cF.intervalIntegrable _ _) (cY.intervalIntegrable _ _), intervalIntegral.integral_const_mul, smul_eq_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => d' a) (cF.intervalIntegrable _ _)] at int
  linarith [(abs_le.mp e1).1, (abs_le.mp e2).2]
/-! ### Part B. The bounds from one size -/

/-- **From three bounds to the lower bound of the state.** `e` is a number for the energy. In the ball of the radius `r` the energy is at most `U e` at all sizes, with the weight it is at least `e / Y`, and the energy of the slopes is at most `A e`. Then `e` is at most a fixed number times the state between the sizes `α'` and `β'`, if `κ` is small. -/
theorem closing {α' β' r b U Y A : ℝ} (hα : α ≤ α') (w : α' < β') (hβ : β' ≤ β) (m0 : 0 < m) (r0 : 0 ≤ r) (b0 : 0 ≤ b) (U0 : 0 ≤ U) (Y0 : 0 < Y) (A0 : 0 ≤ A) : ∃ L κ₁ : ℝ, 0 ≤ L ∧ 0 < κ₁ ∧
    ∀ (κ : ℝ) (B B₀ : (Fin (n + 1) → ℝ) → W →L[ℝ] W) (φ : (Fin (n + 1) → ℝ) → W) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W), 0 < κ → κ ≤ κ₁ → Firm α β m C B B₀ → Twice φ φ₁ φ₂ →
      (∀ q, q 0 ∈ Icc α β → Holds κ B φ φ₂ 0 q) → (∀ a ∈ Icc α β, ∀ f ∈ disc n r, ∀ u, ⟪u, B (join a f) u⟫_ℝ ≤ b * ‖u‖ ^ 2) → ∀ e : ℝ, 0 ≤ e →
      (∀ a ∈ Icc α β, ∫ f in disc n r, dens κ B φ φ₁ (join a f) ≤ U * e) → (∀ a ∈ Icc α β, e ≤ Y * ∫ f in disc n r, bump r f * dens κ B φ φ₁ (join a f)) →
      (∀ a ∈ Icc α β, ∑ x : Fin n, ∫ f in disc n r, second κ B φ₁ φ₂ x (join a f) ≤ A * e) → e ≤ L * ∫ a in α'..β', ∫ f in disc n r, ‖φ (join a f)‖ ^ 2 := by
  have w0 : 0 < β' - α' := sub_pos.mpr w
  obtain ⟨l, hl⟩ : ∃ l, l = 4 * Y * (r ^ 4 * A) + 1 := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  have small : l⁻¹ * (r ^ 4 * A) ≤ Y⁻¹ / 4 := by
    rw [← div_eq_inv_mul, div_le_div_iff₀ l0 (by norm_num), hl, mul_add, mul_one, show Y⁻¹ * (4 * Y * (r ^ 4 * A)) = r ^ 4 * A * 4 by field_simp]
    linarith [inv_pos.mpr Y0]
  obtain ⟨Z₁, h₁⟩ : ∃ Z₁, Z₁ = 4 * r ^ 3 * (n * m⁻¹ + 1) * U := ⟨_, rfl⟩
  obtain ⟨Z₂, h₂⟩ : ∃ Z₂, Z₂ = r ^ 4 * (1 + m⁻¹) * U := ⟨_, rfl⟩
  have z₁ : 0 ≤ Z₁ := by rw [h₁]; positivity
  have z₂ : 0 ≤ Z₂ := by rw [h₂]; positivity
  have μ0 : 0 < min 1 (β' - α') := lt_min one_pos w0
  refine ⟨2 * (r ^ 4 * (n * l + 2 * b)) * Y / (β' - α'), Y⁻¹ * min 1 (β' - α') / (16 * (Z₁ + Z₂ + 1)), by positivity, by positivity, fun κ B B₀ φ φ₁ φ₂ κ0 κ1 F t h top e e0 up low sec => ?_⟩
  rw [le_div_iff₀ (by positivity)] at κ1
  have Yi := inv_pos.mpr Y0
  have k₁ : κ * Z₁ ≤ Y⁻¹ / 16 := by
    have := mul_le_mul_of_nonneg_left (min_le_left 1 (β' - α')) Yi.le
    nlinarith [mul_nonneg κ0.le z₂]
  have k₂ : κ * Z₂ ≤ (β' - α') * Y⁻¹ / 16 := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (β' - α')) Yi.le
    nlinarith [mul_nonneg κ0.le z₁]
  have sub : ∀ a ∈ Icc α' β', a ∈ Icc α β := fun a ha => ⟨hα.trans ha.1, ha.2.trans hβ⟩
  have bal : ∀ a ∈ Icc α' β', Y⁻¹ * e * (5 / 8) ≤ (∫ f in disc n r, bump r f * flux₁ κ φ φ₁ φ₂ (join a f)) + r ^ 4 * (n * l + 2 * b) * ∫ f in disc n r, ‖φ (join a f)‖ ^ 2 := fun a ha => by
    have b1 := weighed F κ0 t r0 l0 b0 (sub a ha) (fun f => h _ (sub a ha)) (top a (sub a ha))
    have b2 := mul_le_mul_of_nonneg_left (sec a (sub a ha)) (by positivity : 0 ≤ r ^ 4 * l⁻¹)
    have b3 := mul_le_mul_of_nonneg_right small e0
    have b4 := mul_le_mul_of_nonneg_left (up a (sub a ha)) (by positivity : 0 ≤ κ * (4 * r ^ 3 * (n * m⁻¹ + 1)))
    have b5 := mul_le_mul_of_nonneg_right k₁ e0
    have b6 : Y⁻¹ * e ≤ ∫ f in disc n r, bump r f * dens κ B φ φ₁ (join a f) := (inv_mul_le_iff₀ Y0).mpr (low a (sub a ha))
    rw [h₁] at b5
    linarith [mul_nonneg Yi.le e0]
  have en : ∀ a ∈ Icc α β, |∫ f in disc n r, bump r f * flux κ φ φ₁ (join a f)| ≤ (β' - α') * Y⁻¹ / 16 * e := fun a ha => by
    have s1 := ends (r := r) F κ0 t ha
    have s2 := mul_le_mul_of_nonneg_left (up a ha) (by positivity : 0 ≤ κ * (r ^ 4 * (1 + m⁻¹)))
    have s3 := mul_le_mul_of_nonneg_right k₂ e0
    rw [h₂] at s3
    linarith
  have sum := through t w.le bal (en α' (sub _ ⟨le_rfl, w.le⟩)) (en β' (sub _ ⟨w.le, le_rfl⟩))
  have half : (β' - α') * Y⁻¹ * e ≤ 2 * (r ^ 4 * (n * l + 2 * b)) * ∫ a in α'..β', ∫ f in disc n r, ‖φ (join a f)‖ ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left half (by positivity : 0 ≤ Y / (β' - α'))
  calc e = Y / (β' - α') * ((β' - α') * Y⁻¹ * e) := by field_simp
    _ ≤ _ := this
    _ = _ := by ring

/-- What is known about a state that solves the equation, with the bounds of the potential in the ball of the radius `R₁`. Nothing is asked of the state. -/
structure Near (α β m C κ M b R₁ : ℝ) (B B₀ : (Fin (n + 1) → ℝ) → W →L[ℝ] W) (φ : (Fin (n + 1) → ℝ) → W) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) : Prop where
  pos : 0 < κ
  firm : Firm α β m C B B₀
  twice : Twice φ φ₁ φ₂
  holds : ∀ q, q 0 ∈ Icc α β → Holds κ B φ φ₂ 0 q
  low : 0 ≤ b
  lip : ∀ x : Fin n, ∀ a ∈ Icc α β, ∀ f ∈ disc n R₁, ∀ h : ℝ, |h| ≤ 1 → ‖B (join a f + h • along x.succ) - B (join a f)‖ ≤ M * |h|
  top : ∀ a ∈ Icc α β, ∀ f ∈ disc n R₁, ∀ u, ⟪u, B (join a f) u⟫_ℝ ≤ b * ‖u‖ ^ 2

section
variable {M b R₁ : ℝ}

/-- Two sizes differ at most by the length of the range. -/
theorem apart {a a₀ : ℝ} (h₀ : a₀ ∈ Icc α β) (ha : a ∈ Icc α β) : |a - a₀| ≤ β - α := abs_sub_le_iff.mpr ⟨by linarith [ha.2, h₀.1], by linarith [ha.1, h₀.2]⟩

/-- The energy at the first size in the large ball, by the state and its slopes there. -/
theorem Near.start (g : Near α β m C κ M b R₁ B B₀ φ φ₁ φ₂) {a₀ : ℝ} (h₀ : a₀ ∈ Icc α β) : ∫ f in disc n R₁, dens κ B φ φ₁ (join a₀ f) ≤ (1 + b) * ∫ f in disc n R₁, full κ φ φ₁ (join a₀ f) := by
  have kc := disc_compact (n := n) R₁
  have b0 := g.low
  have iD := adds kc a₀ (g := dens κ B φ φ₁) (dens_cont g.firm.cont g.twice.cont g.twice.cont₁)
  have iF := adds kc a₀ (g := full κ φ φ₁) (full_cont g.twice.cont g.twice.cont₁)
  rw [← integral_const_mul]
  refine setIntegral_mono_on iD (iF.const_mul (1 + b)) kc.measurableSet fun f hf => ?_
  have h1 := g.top a₀ h₀ f hf (φ (join a₀ f))
  have h2 : 0 ≤ b * (κ ^ 2 * ∑ i, ‖φ₁ i (join a₀ f)‖ ^ 2) := by positivity
  have h3 := sq_nonneg ‖φ (join a₀ f)‖
  unfold dens full
  linarith

/-- **The energy in a ball at every size is bounded by the large ball at the first size.** -/
theorem Near.up (g : Near α β m C κ M b R₁ B B₀ φ φ₁ φ₂) {a₀ a s : ℝ} (h₀ : a₀ ∈ Icc α β) (ha : a ∈ Icc α β) (s0 : 0 ≤ s) (le : s + (β - α) + 1 ≤ R₁) :
    ∫ f in disc n s, dens κ B φ φ₁ (join a f) ≤ Real.exp ((C + 1) * (β - α)) * (R₁ ^ 4 * ∫ f in disc n R₁, dens κ B φ φ₁ (join a₀ f)) := by
  have := nearby g.firm g.pos g.twice g.holds h₀ ha s0 zero_le_one (ρ := R₁) (by linarith [apart h₀ ha])
  rwa [one_pow, one_mul] at this

/-- **The energy near the middle does not get lost.** The energy at every size in the ball of the radius `ρ + 1 / 2`, with the weight, is at least a fixed part of what is in the ball of the radius `R₀` at the first size. -/
theorem Near.keeps (g : Near α β m C κ M b R₁ B B₀ φ φ₁ φ₂) {a₀ a R₀ ρ : ℝ} (h₀ : a₀ ∈ Icc α β) (ha : a ∈ Icc α β) (R0 : 0 ≤ R₀) (le : R₀ + (β - α) + 1 / 2 ≤ ρ) :
    ∫ f in disc n R₀, full κ φ φ₁ (join a₀ f) ≤ (1 + m⁻¹) * (256 * (Real.exp ((C + 1) * (β - α)) * ρ ^ 4)) * ∫ f in disc n (ρ + 1 / 2), bump (ρ + 1 / 2) f * dens κ B φ φ₁ (join a f) := by
  have m0 := g.firm.low
  have d0 := (abs_nonneg _).trans (apart h₀ ha)
  have e1 := full_le (κ := κ) g.firm g.twice (disc_compact (n := n) R₀) h₀
  have e2 := nearby g.firm g.pos g.twice g.holds ha h₀ R0 (by norm_num : (0 : ℝ) ≤ 1 / 2) (ρ := ρ) (by linarith [apart ha h₀])
  have cD : Continuous fun f => dens κ B φ φ₁ (join a f) := (dens_cont g.firm.cont g.twice.cont g.twice.cont₁).comp (by fun_prop)
  have e3 := low_sum (n := n) (by linarith : 0 ≤ ρ) (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_refl (ρ + 1 / 2)) le_rfl cD fun f => dens_low g.firm φ φ₁ ha
  have e4 := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ Real.exp ((C + 1) * (β - α)) * ρ ^ 4)
  have e5 : ∫ f in disc n R₀, dens κ B φ φ₁ (join a₀ f) ≤ 256 * (Real.exp ((C + 1) * (β - α)) * ρ ^ 4) * ∫ f in disc n (ρ + 1 / 2), bump (ρ + 1 / 2) f * dens κ B φ φ₁ (join a f) := by linarith
  refine (e1.trans (mul_le_mul_of_nonneg_left e5 (by positivity))).trans_eq ?_
  ring

/-- **The energy of the slopes along the field in a ball at every size,** from the bounds at the first size. -/
theorem Near.seconds [CompleteSpace W] (g : Near α β m C κ M b R₁ B B₀ φ φ₁ φ₂) {a₀ a r P : ℝ} (h₀ : a₀ ∈ Icc α β) (ha : a ∈ Icc α β) (r0 : 0 ≤ r) (le : r + (β - α) + 2 ≤ R₁)
    (mom : ∑ x : Fin n, ∫ f in disc n R₁, κ ^ 4 * ∑ i, ‖φ₂ i x.succ (join a₀ f)‖ ^ 2 ≤ P ^ 2 * ∫ f in disc n R₁, full κ φ φ₁ (join a₀ f)) :
    ∑ x : Fin n, ∫ f in disc n r, second κ B φ₁ φ₂ x (join a f) ≤ Real.exp ((C + 1) * (β - α)) * ((R₁ ^ 4 * (P ^ 2 * (1 + m⁻¹) + b) + n * (R₁ ^ 4 * (M ^ 2 * (m⁻¹ * (16 * (Real.exp ((C + 1) * (β - α)) * R₁ ^ 4)))))) * ∫ f in disc n R₁, dens κ B φ φ₁ (join a₀ f)) := by
  have d0 := (abs_nonneg _).trans (apart h₀ ha)
  have m0 := g.firm.low
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = r + (β - α) + 1 := ⟨_, rfl⟩
  have ρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have ρ1 : ρ ≤ R₁ := by rw [hρ]; linarith
  have E1 : 0 ≤ ∫ f in disc n R₁, dens κ B φ φ₁ (join a₀ f) := integral_nonneg fun f => dens_low g.firm φ φ₁ h₀
  have p4 : ρ ^ 4 ≤ R₁ ^ 4 := pow_le_pow_left₀ ρ0 ρ1 4
  have st := second_start g.firm g.twice (disc_compact (n := n) R₁) h₀ g.low (g.top a₀ h₀) mom
  have each : ∀ x : Fin n, ∫ f in disc n r, second κ B φ₁ φ₂ x (join a f) ≤ Real.exp ((C + 1) * (β - α)) * (R₁ ^ 4 * (∫ f in disc n R₁, second κ B φ₁ φ₂ x (join a₀ f))
      + R₁ ^ 4 * (M ^ 2 * (m⁻¹ * (16 * (Real.exp ((C + 1) * (β - α)) * (R₁ ^ 4 * ∫ f in disc n R₁, dens κ B φ φ₁ (join a₀ f))))))) := fun x => by
    have pos : ∀ f, 0 ≤ second κ B φ₁ φ₂ x (join a₀ f) := fun f => dens_low g.firm _ _ (q := join a₀ f) h₀
    have grow : ∫ f in disc n ρ, second κ B φ₁ φ₂ x (join a₀ f) ≤ ∫ f in disc n R₁, second κ B φ₁ φ₂ x (join a₀ f) :=
      setIntegral_mono_set (adds (disc_compact R₁) a₀ (second_cont g.firm g.twice x)) (Filter.Eventually.of_forall pos) (disc_mono ρ0 ρ1).eventuallyLE
    refine (slopes_near g.firm g.pos g.twice g.holds x (fun a ha f hf => g.lip x a ha f (disc_mono ρ0 ρ1 hf)) r0 (ρ := ρ) (R₁ := R₁) (by rw [hρ]; linarith [apart h₀ ha]) (by rw [hρ]; linarith) h₀ ha).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul p4 grow (integral_nonneg pos) (by positivity)) (mul_le_mul_of_nonneg_right p4 (by positivity))) (Real.exp_pos _).le
  have sum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => each x
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  refine sum.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have := mul_le_mul_of_nonneg_left st (by positivity : 0 ≤ R₁ ^ 4)
  linarith
end
end

#print axioms lean_cont
#print axioms part_cont
#print axioms part_join
#print axioms weight_place
#print axioms weight_size
#print axioms lean_le
#print axioms edge
#print axioms weighed_point
#print axioms single_cont
#print axioms single_none
#print axioms turned_none
#print axioms weighed
#print axioms ends
#print axioms through
#print axioms closing
#print axioms apart
#print axioms Near.start
#print axioms Near.up
#print axioms Near.keeps
#print axioms Near.seconds

end Fieldheld
