import Strongweak
import Drum

/- **The energy of a state with one size of space and a field at several places.**

The variables are the size `a` and the values `f x` of a field at `n` places (`join a f`). A state `φ` has two continuous slopes (`Twice`) and solves `κ² (∑ φ_xx - φ_aa) = B φ + S` (`Holds`). `κ` stands for `K⁻¹`. `B` is the potential together with the energy of the content, and `S` is a source. In this file the states are in a real space with an inner product. A complex one is also a real one.

**What is proved.** The order of the two slopes does not matter (`Twice.even`). The energy at a point is `κ² ∑ ‖φ₁ i‖² + ⟪φ, B φ⟫` (`dens`). Added up over the field values, with a weight that falls fast enough, it grows with the size at most at a fixed rate and by what the source brings (`grows`, `passes`). A state that is zero for fields larger than `R₀` at the size `a₀` is zero for fields larger than `R₀ + |a - a₀|` at the size `a` (`outside`).

**What this does not show.** Nothing is said about the existence of solutions. `B` has to be positive for the sizes in question. -/
namespace Fieldenergy
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-! ### Part A. One size and the field at the places -/

/-- All the variables: the size `a` and the field `f`. -/
def join (a : ℝ) (f : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons a f

@[simp] theorem join_zero (a : ℝ) (f : Fin n → ℝ) : join a f 0 = a := rfl
@[simp] theorem join_succ (a : ℝ) (f : Fin n → ℝ) (x : Fin n) : join a f x.succ = f x := rfl

/-- Every point is a size and a field. -/
theorem join_all (q : Fin (n + 1) → ℝ) : join (q 0) (fun x => q x.succ) = q := Fin.cons_self_tail q

@[fun_prop] theorem join_cont {X : Type*} [TopologicalSpace X] {a : X → ℝ} {f : X → Fin n → ℝ} (ca : Continuous a) (cf : Continuous f) : Continuous fun z => join (a z) (f z) :=
  Continuous.finCons (A := fun _ => ℝ) ca cf

/-- A step along the size. -/
theorem join_size (a : ℝ) (f : Fin n → ℝ) (t : ℝ) : join a f + t • along 0 = join (a + t) f := by
  funext i
  refine Fin.cases ?_ (fun x => ?_) i
  · simp [along]
  · simp [along, Fin.succ_ne_zero]

/-- A step along the field at the place `x`. -/
theorem join_place (a : ℝ) (f : Fin n → ℝ) (x : Fin n) (t : ℝ) : join a f + t • along x.succ = join a (f + t • along x) := by
  funext i
  refine Fin.cases ?_ (fun y => ?_) i
  · simp [along, (Fin.succ_ne_zero x).symm]
  · simp [along, Pi.single_apply]

/-- **The slope of a sum over the field values.** Everything is continuous and the sum is over a closed and bounded set. -/
theorem sum_slope {k : Set (Fin n → ℝ)} (kc : IsCompact k) {g g' : (Fin (n + 1) → ℝ) → ℝ} (cg : Continuous g) (cg' : Continuous g') (d : Slope (along 0) g g') (a : ℝ) :
    HasDerivAt (fun a => ∫ f in k, g (join a f)) (∫ f in k, g' (join a f)) a := by
  have dd : ∀ b f, HasDerivAt (fun a => g (join a f)) (g' (join b f)) b := fun b f => by
    have := d.line (join 0 f) b
    simpa only [join_size, zero_add] using this
  have I : ∀ b, IntegrableOn (fun f => g (join b f)) k := fun b => (by fun_prop : Continuous fun f => g (join b f)).continuousOn.integrableOn_compact kc
  rw [hasDerivAt_iff_tendsto_slope]
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := a - 1) (b := a + 1)).prod kc).exists_bound_of_continuousOn (f := fun p : ℝ × (Fin n → ℝ) => g' (join p.1 p.2)) (by fun_prop)
  have e : ∀ y, slope (fun a => ∫ f in k, g (join a f)) a y = ∫ f in k, slope (fun a => g (join a f)) a y := fun y => by
    simp only [slope_def_field]
    rw [← integral_sub (I y) (I a), ← integral_div]
  refine Filter.Tendsto.congr (fun y => (e y).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) (Filter.Eventually.of_forall fun y => ?_) ?_ (integrableOn_const kc.measure_lt_top.ne) (Filter.Eventually.of_forall fun f => hasDerivAt_iff_tendsto_slope.mp (dd a f))
  · simp only [slope_def_field]
    exact (by fun_prop : Continuous fun f => (g (join y f) - g (join a f)) / (y - a)).aestronglyMeasurable
  · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith : a - 1 < a) (by linarith : a < a + 1)), self_mem_nhdsWithin] with y h1 h2
    filter_upwards [ae_restrict_mem kc.measurableSet] with f hf
    have m := (convex_Icc (a - 1) (a + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun a => g (join a f)) (f' := fun a => g' (join a f)) (C := C) (fun z _ => (dd z f).hasDerivWithinAt) (fun z hz => hC (z, f) ⟨hz, hf⟩) (show a ∈ Icc (a - 1) (a + 1) by constructor <;> linarith) (Ioo_subset_Icc_self h1)
    rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h2))]
    exact m

/-- A slope of a function that is zero near a point is zero there. -/
theorem slope_out {m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {e : Fin m → ℝ} {g : (Fin m → ℝ) → X} {g' : X} {f : Fin m → ℝ} (d : HasDerivAt (fun t : ℝ => g (f + t • e)) g' 0) (z : ∀ᶠ p in 𝓝 f, g p = 0) : g' = 0 := by
  have c : Filter.Tendsto (fun t : ℝ => f + t • e) (𝓝 0) (𝓝 f) := by
    have : Continuous fun t : ℝ => f + t • e := by fun_prop
    simpa using this.tendsto 0
  have : (fun t : ℝ => g (f + t • e)) =ᶠ[𝓝 0] fun _ => 0 := c.eventually z
  exact d.unique ((hasDerivAt_const (0 : ℝ) (0 : X)).congr_of_eventuallyEq this)

/-- Slopes along the field add up to nothing. -/
theorem place_none {k : Set (Fin n → ℝ)} (kc : IsCompact k) {x : Fin n} {g g' : (Fin (n + 1) → ℝ) → ℝ} (cg : Continuous g) (cg' : Continuous g') (d : Slope (along x.succ) g g') {a : ℝ} (z : ∀ f ∉ k, g (join a f) = 0) :
    ∫ f in k, g' (join a f) = 0 := by
  have s : Slope (along x) (fun f => g (join a f)) fun f => g' (join a f) := fun f => by
    have := d (join a f)
    simpa only [join_place] using this
  have z' : ∀ f ∉ k, g' (join a f) = 0 := fun f hf => slope_out (s f) (Filter.eventually_of_mem (kc.isClosed.isOpen_compl.mem_nhds hf) z)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z']
  exact no_slope kc (by fun_prop) (by fun_prop) z z' s

/-! ### Part B. A state with two slopes -/

/-- `φ` has the continuous slopes `φ₁ i`, and these have the continuous slopes `φ₂ i j`. -/
structure Twice (φ : (Fin (n + 1) → ℝ) → W) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) : Prop where
  cont : Continuous φ
  cont₁ : ∀ i, Continuous (φ₁ i)
  cont₂ : ∀ i j, Continuous (φ₂ i j)
  slope : ∀ i, Slope (along i) φ (φ₁ i)
  slope₁ : ∀ i j, Slope (along j) (φ₁ i) (φ₂ i j)

/-- **The order of two slopes does not matter.** -/
theorem Twice.even {φ : (Fin (n + 1) → ℝ) → W} {φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W} (t : Twice φ φ₁ φ₂) (i j : Fin (n + 1)) (q : Fin (n + 1) → ℝ) : φ₂ i j q = φ₂ j i q := by
  refine ext_inner_left ℝ fun w => ?_
  have c1 := t.cont₁ i
  have c2 := t.cont₂ i j
  have inn : ∀ {g g' : (Fin (n + 1) → ℝ) → W} {e : Fin (n + 1) → ℝ}, Slope e g g' → ∀ p s, HasDerivAt (fun s : ℝ => ⟪w, g (p + s • e)⟫_ℝ) ⟪w, g' (p + s • e)⟫_ℝ s := fun d p s => by
    simpa using (hasDerivAt_const s w).inner ℝ (d.line p s)
  have step : ∀ s u : ℝ, ∫ θ in (0 : ℝ)..s, ⟪w, φ₁ i (q + u • along j + θ • along i)⟫_ℝ = ⟪w, φ (q + s • along i + u • along j)⟫_ℝ - ⟪w, φ (q + u • along j)⟫_ℝ := fun s u => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => inn (t.slope i) (q + u • along j) θ) ((by fun_prop : Continuous fun θ : ℝ => ⟪w, φ₁ i (q + u • along j + θ • along i)⟫_ℝ).intervalIntegrable _ _), zero_smul, add_zero, add_right_comm]
  have half : ∀ s : ℝ, ∫ θ in (0 : ℝ)..s, ⟪w, φ₂ i j (q + θ • along i)⟫_ℝ = ⟪w, φ₁ j (q + s • along i)⟫_ℝ - ⟪w, φ₁ j q⟫_ℝ := fun s => by
    have l := Drum.inside (F := fun u θ => ⟪w, φ₁ i (q + u • along j + θ • along i)⟫_ℝ) (F' := fun u θ => ⟪w, φ₂ i j (q + θ • along i + u • along j)⟫_ℝ) (fun u => by fun_prop) (by fun_prop) (fun u θ => by
      simpa only [add_right_comm] using inn (t.slope₁ i j) (q + θ • along i) u) 0 s 0
    simp only [step, zero_smul, add_zero] at l
    have r := (inn (t.slope j) (q + s • along i) 0).sub (inn (t.slope j) q 0)
    simp only [zero_smul, add_zero] at r
    exact l.unique r
  have l : HasDerivAt (fun s : ℝ => ∫ θ in (0 : ℝ)..s, ⟪w, φ₂ i j (q + θ • along i)⟫_ℝ) ⟪w, φ₂ i j (q + (0 : ℝ) • along i)⟫_ℝ 0 := by
    have c : Continuous fun θ : ℝ => ⟪w, φ₂ i j (q + θ • along i)⟫_ℝ := by fun_prop
    exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  simp only [half] at l
  have r := (inn (t.slope₁ j i) q 0).sub_const ⟪w, φ₁ j q⟫_ℝ
  have := l.unique r
  simpa only [zero_smul, add_zero] using this

/-! ### Part C. The energy and its slope -/

/-- **What is asked of the potential and the energy of the content together.** `B` is continuous with the slope `B₀` in the size. For sizes from `α` to `β` it is symmetric, at least `m > 0`, and its slope is at most `C` times as large as itself. -/
structure Firm (α β m C : ℝ) (B B₀ : (Fin (n + 1) → ℝ) → W →L[ℝ] W) : Prop where
  low : 0 < m
  grow : 0 ≤ C
  cont : Continuous B
  cont₀ : Continuous B₀
  slope : Slope (along 0) B B₀
  even : ∀ q, q 0 ∈ Icc α β → ∀ u v, ⟪B q u, v⟫_ℝ = ⟪u, B q v⟫_ℝ
  pos : ∀ q, q 0 ∈ Icc α β → ∀ u, m * ‖u‖ ^ 2 ≤ ⟪u, B q u⟫_ℝ
  rate : ∀ q, q 0 ∈ Icc α β → ∀ u, |⟪u, B₀ q u⟫_ℝ| ≤ C * ⟪u, B q u⟫_ℝ

/-- **The energy at a point.** `κ` stands for `K⁻¹`. -/
noncomputable def dens (κ : ℝ) (B : (Fin (n + 1) → ℝ) → W →L[ℝ] W) (φ : (Fin (n + 1) → ℝ) → W) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (q : Fin (n + 1) → ℝ) : ℝ := κ ^ 2 * ∑ i, ‖φ₁ i q‖ ^ 2 + ⟪φ q, B q (φ q)⟫_ℝ

/-- The slope of the energy in the size. -/
noncomputable def rise (κ : ℝ) (B B₀ : (Fin (n + 1) → ℝ) → W →L[ℝ] W) (φ : (Fin (n + 1) → ℝ) → W) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (q : Fin (n + 1) → ℝ) : ℝ :=
  κ ^ 2 * ∑ i, 2 * ⟪φ₁ i q, φ₂ i 0 q⟫_ℝ + (⟪φ q, B₀ q (φ q) + B q (φ₁ 0 q)⟫_ℝ + ⟪φ₁ 0 q, B q (φ q)⟫_ℝ)

/-- The equation at a point, with a source `S`. -/
def Holds (κ : ℝ) (B : (Fin (n + 1) → ℝ) → W →L[ℝ] W) (φ : (Fin (n + 1) → ℝ) → W) (φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (S : W) (q : Fin (n + 1) → ℝ) : Prop :=
  κ ^ 2 • (∑ x : Fin n, φ₂ x.succ x.succ q - φ₂ 0 0 q) = B q (φ q) + S

section
variable {α β m C κ : ℝ} {B B₀ : (Fin (n + 1) → ℝ) → W →L[ℝ] W} {φ : (Fin (n + 1) → ℝ) → W} {φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}

/-- The energy is continuous. -/
theorem dens_cont (cB : Continuous B) (c : Continuous φ) (c₁ : ∀ i, Continuous (φ₁ i)) : Continuous (dens κ B φ φ₁) := by unfold dens; fun_prop

/-- The slope of the energy is continuous. -/
theorem rise_cont (F : Firm α β m C B B₀) (t : Twice φ φ₁ φ₂) : Continuous (rise κ B B₀ φ φ₁ φ₂) := by
  have b := F.cont
  have b₀ := F.cont₀
  have c := t.cont
  have c₁ := t.cont₁
  have c₂ := t.cont₂
  exact (continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_const.mul ((c₁ i).inner (c₂ i 0)))).add ((c.inner ((b₀.clm_apply c).add (b.clm_apply (c₁ 0)))).add ((c₁ 0).inner (b.clm_apply c)))

/-- The energy has the slope `rise`. -/
theorem dens_slope (F : Firm α β m C B B₀) (t : Twice φ φ₁ φ₂) : Slope (along 0) (dens κ B φ φ₁) (rise κ B B₀ φ φ₁ φ₂) := fun q => by
  have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (t.slope₁ i 0 q).norm_sq).const_mul (κ ^ 2)
  have h2 := (t.slope 0 q).inner ℝ ((F.slope q).clm_apply (t.slope 0 q))
  have := h1.add h2
  simpa only [zero_smul, add_zero] using this

/-- The energy is never negative. -/
theorem dens_low (F : Firm α β m C B B₀) (φ : (Fin (n + 1) → ℝ) → W) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) {q : Fin (n + 1) → ℝ} (hq : q 0 ∈ Icc α β) : 0 ≤ dens κ B φ φ₁ q :=
  add_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ((mul_nonneg F.low.le (sq_nonneg _)).trans (F.pos q hq _))

/-- **The slope of the energy where the equation holds.** -/
theorem rise_is (F : Firm α β m C B B₀) {S : W} {q : Fin (n + 1) → ℝ} (hq : q 0 ∈ Icc α β) (h : Holds κ B φ φ₂ S q) :
    rise κ B B₀ φ φ₁ φ₂ q = κ ^ 2 * ∑ x : Fin n, 2 * (⟪φ₂ x.succ 0 q, φ₁ x.succ q⟫_ℝ + ⟪φ₁ 0 q, φ₂ x.succ x.succ q⟫_ℝ) + ⟪φ q, B₀ q (φ q)⟫_ℝ - 2 * ⟪φ₁ 0 q, S⟫_ℝ := by
  have e := congrArg (fun z => ⟪φ₁ 0 q, z⟫_ℝ) h
  simp only [inner_smul_right, inner_sub_right, inner_add_right, inner_sum] at e
  have s := F.even q hq (φ q) (φ₁ 0 q)
  rw [real_inner_comm] at s
  have c : ∀ x : Fin n, ⟪φ₁ x.succ q, φ₂ x.succ 0 q⟫_ℝ = ⟪φ₂ x.succ 0 q, φ₁ x.succ q⟫_ℝ := fun x => real_inner_comm _ _
  simp only [rise, Fin.sum_univ_succ, inner_add_right, ← Finset.mul_sum, Finset.sum_add_distrib, c]
  linear_combination (-2 : ℝ) * e + (-1 : ℝ) * s

/-- A sum of products, by the squares. -/
theorem side {c : Fin n → ℝ} {d : ℝ} (hc : ∑ x, c x ^ 2 ≤ d ^ 2) (u : W) (v : Fin n → W) : |∑ x, 2 * (c x * ⟪u, v x⟫_ℝ)| ≤ |d| * (‖u‖ ^ 2 + ∑ x, ‖v x‖ ^ 2) := by
  have s0 : 0 ≤ ∑ x, ‖v x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have a : |∑ x, c x * ⟪u, v x⟫_ℝ| ≤ |d| * (‖u‖ * √(∑ x, ‖v x‖ ^ 2)) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity) |> fun h => h
    calc (∑ x, c x * ⟪u, v x⟫_ℝ) ^ 2 ≤ (∑ x, c x ^ 2) * ∑ x, ⟪u, v x⟫_ℝ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ d ^ 2 * ∑ x, ‖u‖ ^ 2 * ‖v x‖ ^ 2 := by
        refine mul_le_mul hc (Finset.sum_le_sum fun x _ => ?_) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = (|d| * (‖u‖ * √(∑ x, ‖v x‖ ^ 2))) ^ 2 := by rw [← Finset.mul_sum, mul_pow, mul_pow, sq_abs, Real.sq_sqrt s0]
  rw [← Finset.mul_sum, abs_mul, abs_two]
  have b := mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖u‖ √(∑ x, ‖v x‖ ^ 2)) (abs_nonneg d)
  rw [Real.sq_sqrt s0] at b
  linarith

/-- A weight for the sum over the field values, with its slopes. -/
structure Cut (χ : (Fin (n + 1) → ℝ) → ℝ) (χ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ) : Prop where
  cont : Continuous χ
  cont₁ : ∀ i, Continuous (χ₁ i)
  slope : ∀ i, Slope (along i) χ (χ₁ i)

/-- The part of the slope that is not a slope along the field, at a point. -/
theorem point (F : Firm α β m C B B₀) (κ0 : 0 < κ) {S : W} {q : Fin (n + 1) → ℝ} (hq : q 0 ∈ Icc α β) (h : Holds κ B φ φ₂ S q) (ev : ∀ x : Fin n, φ₂ 0 x.succ q = φ₂ x.succ 0 q)
    {σ c₀ c : ℝ} {c₁ : Fin n → ℝ} (hσ : |σ| = 1) (c0 : 0 ≤ c) (back : σ * c₀ ≤ 0) (narrow : ∑ x, c₁ x ^ 2 ≤ c₀ ^ 2) :
    σ * (c₀ * dens κ B φ φ₁ q + c * rise κ B B₀ φ φ₁ φ₂ q) - σ * κ ^ 2 * ∑ x : Fin n, 2 * (c₁ x * ⟪φ₁ 0 q, φ₁ x.succ q⟫_ℝ + c * (⟪φ₂ 0 x.succ q, φ₁ x.succ q⟫_ℝ + ⟪φ₁ 0 q, φ₂ x.succ x.succ q⟫_ℝ))
      ≤ (C + 1) * (c * dens κ B φ φ₁ q) + κ⁻¹ ^ 2 * (c * ‖S‖ ^ 2) := by
  have sd := side narrow (φ₁ 0 q) fun x => φ₁ x.succ q
  have n0 : ‖φ₁ 0 q‖ ^ 2 + ∑ x : Fin n, ‖φ₁ x.succ q‖ ^ 2 = ∑ i, ‖φ₁ i q‖ ^ 2 := (Fin.sum_univ_succ fun i => ‖φ₁ i q‖ ^ 2).symm
  rw [n0] at sd
  have B1 := F.rate q hq (φ q)
  have B2 := (mul_nonneg F.low.le (sq_nonneg _)).trans (F.pos q hq (φ q))
  have ab : |c₀| = -(σ * c₀) := by rw [← abs_of_nonpos back, abs_mul, hσ, one_mul]
  have k2 : 0 < κ ^ 2 := by positivity
  have first : ‖φ₁ 0 q‖ ^ 2 ≤ ∑ i, ‖φ₁ i q‖ ^ 2 := Finset.single_le_sum (f := fun i => ‖φ₁ i q‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
  have sS : |2 * ⟪φ₁ 0 q, S⟫_ℝ| ≤ κ ^ 2 * ‖φ₁ 0 q‖ ^ 2 + κ⁻¹ ^ 2 * ‖S‖ ^ 2 := by
    have y := two_mul_le_add_sq (κ * ‖φ₁ 0 q‖) (κ⁻¹ * ‖S‖)
    have e : 2 * (κ * ‖φ₁ 0 q‖) * (κ⁻¹ * ‖S‖) = 2 * (‖φ₁ 0 q‖ * ‖S‖) := by field_simp
    rw [e, mul_pow, mul_pow] at y
    rw [abs_mul, abs_two]
    linarith [abs_real_inner_le_norm (φ₁ 0 q) S]
  rw [rise_is F hq h]
  simp only [ev, mul_add, Finset.sum_add_distrib]
  set D := ∑ i, ‖φ₁ i q‖ ^ 2
  have σle : ∀ r : ℝ, σ * r ≤ |r| := fun r => by rw [← one_mul |r|, ← hσ, ← abs_mul]; exact le_abs_self _
  have a1 : -(σ * ∑ x : Fin n, 2 * (c₁ x * ⟪φ₁ 0 q, φ₁ x.succ q⟫_ℝ)) ≤ -(σ * c₀) * D := by
    rw [← ab, ← mul_neg]
    refine (σle _).trans ?_
    rw [abs_neg]; exact sd
  have a2 : σ * ⟪φ q, B₀ q (φ q)⟫_ℝ ≤ C * ⟪φ q, B q (φ q)⟫_ℝ := (σle _).trans B1
  have a3 : -(σ * (2 * ⟪φ₁ 0 q, S⟫_ℝ)) ≤ κ ^ 2 * ‖φ₁ 0 q‖ ^ 2 + κ⁻¹ ^ 2 * ‖S‖ ^ 2 := by
    rw [← mul_neg]
    refine (σle _).trans ?_
    rw [abs_neg]; exact sS
  have C0 : 0 ≤ C * ⟪φ q, B q (φ q)⟫_ℝ := (abs_nonneg _).trans B1
  have e1 : ∑ x : Fin n, 2 * (c * ⟪φ₂ x.succ 0 q, φ₁ x.succ q⟫_ℝ) = c * ∑ x : Fin n, 2 * ⟪φ₂ x.succ 0 q, φ₁ x.succ q⟫_ℝ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ x : Fin n, 2 * (c * ⟪φ₁ 0 q, φ₂ x.succ x.succ q⟫_ℝ) = c * ∑ x : Fin n, 2 * ⟪φ₁ 0 q, φ₂ x.succ x.succ q⟫_ℝ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, e2]
  have D0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have b1 := mul_le_mul_of_nonneg_left a1 k2.le
  have b2 := mul_le_mul_of_nonneg_left a2 c0
  have b3 := mul_le_mul_of_nonneg_left a3 c0
  have b4 := mul_nonneg (neg_nonneg.mpr back) B2
  have b5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left first k2.le) c0
  have b6 := mul_nonneg c0 B2
  unfold dens
  rw [show ∑ i, ‖φ₁ i q‖ ^ 2 = D from rfl]
  have b7 := mul_nonneg F.grow (mul_nonneg c0 (mul_nonneg k2.le D0))
  linarith

/-- **The slope of the energy, added up over the field values.** `k` is a closed and bounded set of field values, and outside it the weight or the slope of the state is zero. In the direction `σ` the weight falls at least as fast as it changes along the field. Then the energy grows at most at the rate `C + 1`, and by what the source brings. -/
theorem grows (F : Firm α β m C B B₀) (κ0 : 0 < κ) (t : Twice φ φ₁ φ₂) {S : (Fin (n + 1) → ℝ) → W} (cS : Continuous S) {χ : (Fin (n + 1) → ℝ) → ℝ} {χ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ} (X : Cut χ χ₁) {k : Set (Fin n → ℝ)} (kc : IsCompact k)
    {a : ℝ} (ha : a ∈ Icc α β) (h : ∀ f, Holds κ B φ φ₂ (S (join a f)) (join a f)) (out : ∀ f ∉ k, χ (join a f) = 0 ∨ φ₁ 0 (join a f) = 0) {σ : ℝ} (hσ : |σ| = 1)
    (pos : ∀ f, 0 ≤ χ (join a f)) (back : ∀ f, σ * χ₁ 0 (join a f) ≤ 0) (narrow : ∀ f, ∑ x : Fin n, χ₁ x.succ (join a f) ^ 2 ≤ χ₁ 0 (join a f) ^ 2) :
    ∃ G', HasDerivAt (fun a => ∫ f in k, χ (join a f) * dens κ B φ φ₁ (join a f)) G' a ∧
      σ * G' ≤ (C + 1) * (∫ f in k, χ (join a f) * dens κ B φ φ₁ (join a f)) + κ⁻¹ ^ 2 * ∫ f in k, χ (join a f) * ‖S (join a f)‖ ^ 2 := by
  have cd : Continuous (dens κ B φ φ₁) := dens_cont F.cont t.cont t.cont₁
  have cr := rise_cont (κ := κ) F t
  have cX := X.cont
  have cX₁ := X.cont₁
  have c₁ := t.cont₁
  have c₂ := t.cont₂
  have I : ∀ {g : (Fin (n + 1) → ℝ) → ℝ}, Continuous g → IntegrableOn (fun f => g (join a f)) k := fun cg => (by fun_prop : Continuous fun f => _).continuousOn.integrableOn_compact kc
  have sl : Slope (along 0) (fun q => χ q * dens κ B φ φ₁ q) fun q => χ₁ 0 q * dens κ B φ φ₁ q + χ q * rise κ B B₀ φ φ₁ φ₂ q := fun q => by
    simpa only [zero_smul, add_zero] using (X.slope 0 q).mul (dens_slope F t q)
  refine ⟨_, sum_slope kc (cX.mul cd) (((cX₁ 0).mul cd).add (cX.mul cr)) sl a, ?_⟩
  have g2 : ∀ x : Fin n, Continuous fun q => χ₁ x.succ q * ⟪φ₁ 0 q, φ₁ x.succ q⟫_ℝ + χ q * (⟪φ₂ 0 x.succ q, φ₁ x.succ q⟫_ℝ + ⟪φ₁ 0 q, φ₂ x.succ x.succ q⟫_ℝ) := fun x => by
    have := c₂ 0 x.succ
    have := c₂ x.succ x.succ
    fun_prop
  have none : ∀ x : Fin n, ∫ f in k, (χ₁ x.succ (join a f) * ⟪φ₁ 0 (join a f), φ₁ x.succ (join a f)⟫_ℝ + χ (join a f) * (⟪φ₂ 0 x.succ (join a f), φ₁ x.succ (join a f)⟫_ℝ + ⟪φ₁ 0 (join a f), φ₂ x.succ x.succ (join a f)⟫_ℝ)) = 0 := fun x => by
    refine place_none kc (x := x) (g := fun q => χ q * ⟪φ₁ 0 q, φ₁ x.succ q⟫_ℝ) (by fun_prop) (g2 x) (fun q => ?_) fun f hf => ?_
    · have := (X.slope x.succ q).mul ((t.slope₁ 0 x.succ q).inner ℝ (t.slope₁ x.succ x.succ q))
      simp only [zero_smul, add_zero] at this
      exact this.congr_deriv (by ring)
    · rcases out f hf with z | z
      · show χ (join a f) * _ = 0
        rw [z, zero_mul]
      · show χ (join a f) * ⟪φ₁ 0 (join a f), _⟫_ℝ = 0
        rw [z, inner_zero_left, mul_zero]
  have zero : ∫ f in k, σ * κ ^ 2 * ∑ x : Fin n, 2 * (χ₁ x.succ (join a f) * ⟪φ₁ 0 (join a f), φ₁ x.succ (join a f)⟫_ℝ + χ (join a f) * (⟪φ₂ 0 x.succ (join a f), φ₁ x.succ (join a f)⟫_ℝ + ⟪φ₁ 0 (join a f), φ₂ x.succ x.succ (join a f)⟫_ℝ)) = 0 := by
    rw [integral_const_mul, integral_finset_sum _ fun x _ => (I (g2 x)).const_mul 2]
    simp only [integral_const_mul, none, mul_zero, Finset.sum_const_zero]
  have i1 : IntegrableOn (fun f => σ * (χ₁ 0 (join a f) * dens κ B φ φ₁ (join a f) + χ (join a f) * rise κ B B₀ φ φ₁ φ₂ (join a f))) k := (I (((cX₁ 0).mul cd).add (cX.mul cr))).const_mul σ
  have i2 : IntegrableOn (fun f => σ * κ ^ 2 * ∑ x : Fin n, 2 * (χ₁ x.succ (join a f) * ⟪φ₁ 0 (join a f), φ₁ x.succ (join a f)⟫_ℝ + χ (join a f) * (⟪φ₂ 0 x.succ (join a f), φ₁ x.succ (join a f)⟫_ℝ + ⟪φ₁ 0 (join a f), φ₂ x.succ x.succ (join a f)⟫_ℝ))) k :=
    (integrable_finset_sum _ fun x _ => (I (g2 x)).const_mul 2).const_mul _
  have i3 : IntegrableOn (fun f => (C + 1) * (χ (join a f) * dens κ B φ φ₁ (join a f))) k := (I (cX.mul cd)).const_mul _
  have i4 : IntegrableOn (fun f => κ⁻¹ ^ 2 * (χ (join a f) * ‖S (join a f)‖ ^ 2)) k := (I (g := fun q => χ q * ‖S q‖ ^ 2) (by fun_prop)).const_mul _
  have le := integral_mono (i1.sub i2) (i3.add i4) fun f => point F κ0 (q := join a f) ha (h f) (fun x => t.even 0 x.succ _) hσ (pos f) (back f) (narrow f)
  simp only [Pi.add_apply, Pi.sub_apply] at le
  rw [integral_sub i1 i2, integral_add i3 i4, zero, sub_zero, integral_const_mul, integral_const_mul, integral_const_mul] at le
  exact le
end

/-! ### Part D. From one size to another -/

/-- A number whose slope is at most `c` times itself and a constant grows at most like `exp (c t)`. -/
theorem bounded {G G' : ℝ → ℝ} {σ c D T a₀ : ℝ} (c1 : 1 ≤ c) (D0 : 0 ≤ D) (T0 : 0 ≤ T) (d : ∀ t ∈ Icc 0 T, HasDerivAt G (G' (a₀ + σ * t)) (a₀ + σ * t)) (h : ∀ t ∈ Icc 0 T, σ * G' (a₀ + σ * t) ≤ c * G (a₀ + σ * t) + D) :
    G (a₀ + σ * T) ≤ Real.exp (c * T) * (G a₀ + D) := by
  have d1 : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => Real.exp (-(c * t)) * (G (a₀ + σ * t) + D)) (Real.exp (-(c * t)) * (-(c * 1)) * (G (a₀ + σ * t) + D) + Real.exp (-(c * t)) * (G' (a₀ + σ * t) * (σ * 1))) t := fun t ht => by
    have l : HasDerivAt (fun t => a₀ + σ * t) (σ * 1) t := ((hasDerivAt_id t).const_mul σ).const_add a₀
    exact (((hasDerivAt_id t).const_mul c).neg.exp).mul (((d t ht).comp t l).add_const D)
  have an := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) (fun t ht => (d1 t ht).continuousAt.continuousWithinAt) (fun t ht => (d1 t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => by
    have ht' := interior_subset ht
    rw [(d1 t ht').deriv]
    have e := Real.exp_pos (-(c * t))
    have := h t ht'
    have q : Real.exp (-(c * t)) * (σ * G' (a₀ + σ * t) - c * (G (a₀ + σ * t) + D)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos e.le (by nlinarith)
    linarith
  have := an (left_mem_Icc.mpr T0) (right_mem_Icc.mpr T0) T0
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, add_zero] at this
  have e : Real.exp (c * T) * Real.exp (-(c * T)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have m := mul_le_mul_of_nonneg_left this (Real.exp_pos (c * T)).le
  rw [← mul_assoc, e, one_mul] at m
  linarith

/-- The way from one size to another, up or down. -/
theorem way {α β a₀ a : ℝ} (h₀ : a₀ ∈ Icc α β) (h : a ∈ Icc α β) : ∃ σ : ℝ, |σ| = 1 ∧ a₀ + σ * |a - a₀| = a ∧ ∀ t ∈ Icc 0 |a - a₀|, a₀ + σ * t ∈ Icc α β := by
  rcases le_total a₀ a with l | l
  · refine ⟨1, abs_one, ?_, fun t ht => ?_⟩ <;> rw [abs_of_nonneg (sub_nonneg.mpr l)] at *
    · ring
    · exact ⟨by linarith [h₀.1, ht.1], by linarith [h.2, ht.2]⟩
  · refine ⟨-1, by simp, ?_, fun t ht => ?_⟩ <;> rw [abs_of_nonpos (sub_nonpos.mpr l)] at *
    · ring
    · exact ⟨by linarith [h.1, ht.2], by linarith [h₀.2, ht.1]⟩

section
variable {α β m C κ : ℝ} {B B₀ : (Fin (n + 1) → ℝ) → W →L[ℝ] W} {φ : (Fin (n + 1) → ℝ) → W} {φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}

/-- **The energy with a weight, from one size to another.** -/
theorem passes (F : Firm α β m C B B₀) (κ0 : 0 < κ) (t : Twice φ φ₁ φ₂) {S : (Fin (n + 1) → ℝ) → W} (cS : Continuous S) {χ : (Fin (n + 1) → ℝ) → ℝ} {χ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ} (X : Cut χ χ₁) {k : Set (Fin n → ℝ)} (kc : IsCompact k)
    (h : ∀ q, q 0 ∈ Icc α β → Holds κ B φ φ₂ (S q) q) {a₀ σ T D : ℝ} (T0 : 0 ≤ T) (D0 : 0 ≤ D) (hσ : |σ| = 1) (inside : ∀ s ∈ Icc 0 T, a₀ + σ * s ∈ Icc α β) (out : ∀ s ∈ Icc 0 T, ∀ f ∉ k, χ (join (a₀ + σ * s) f) = 0 ∨ φ₁ 0 (join (a₀ + σ * s) f) = 0)
    (pos : ∀ s ∈ Icc 0 T, ∀ f, 0 ≤ χ (join (a₀ + σ * s) f)) (back : ∀ s ∈ Icc 0 T, ∀ f, σ * χ₁ 0 (join (a₀ + σ * s) f) ≤ 0) (narrow : ∀ s ∈ Icc 0 T, ∀ f, ∑ x : Fin n, χ₁ x.succ (join (a₀ + σ * s) f) ^ 2 ≤ χ₁ 0 (join (a₀ + σ * s) f) ^ 2)
    (source : ∀ s ∈ Icc 0 T, κ⁻¹ ^ 2 * ∫ f in k, χ (join (a₀ + σ * s) f) * ‖S (join (a₀ + σ * s) f)‖ ^ 2 ≤ D) :
    ∫ f in k, χ (join (a₀ + σ * T) f) * dens κ B φ φ₁ (join (a₀ + σ * T) f) ≤ Real.exp ((C + 1) * T) * ((∫ f in k, χ (join a₀ f) * dens κ B φ φ₁ (join a₀ f)) + D) := by
  have g := fun s (hs : s ∈ Icc 0 T) => grows F κ0 t cS X kc (inside s hs) (fun f => h _ (inside s hs)) (out s hs) hσ (pos s hs) (back s hs) (narrow s hs)
  refine bounded (G := fun a => ∫ f in k, χ (join a f) * dens κ B φ φ₁ (join a f)) (G' := deriv fun a => ∫ f in k, χ (join a f) * dens κ B φ φ₁ (join a f)) (c := C + 1) (by linarith [F.grow]) D0 T0 (fun s hs => ?_) fun s hs => ?_
  · obtain ⟨G', d, -⟩ := g s hs
    exact d.differentiableAt.hasDerivAt
  · obtain ⟨G', d, le⟩ := g s hs
    rw [d.deriv]
    exact le.trans (add_le_add le_rfl (source s hs))

/-- The weight for a cone with its tip above or below the middle `c`. -/
noncomputable def cone (c : Fin n → ℝ) (a₀ σ ρ : ℝ) (q : Fin (n + 1) → ℝ) : ℝ := max ((ρ - σ * (q 0 - a₀)) ^ 2 - ∑ x : Fin n, (q x.succ - c x) ^ 2) 0 ^ 2

/-- The slopes of this weight. -/
noncomputable def cone₁ (c : Fin n → ℝ) (a₀ σ ρ : ℝ) (i : Fin (n + 1)) (q : Fin (n + 1) → ℝ) : ℝ :=
  2 * max ((ρ - σ * (q 0 - a₀)) ^ 2 - ∑ x : Fin n, (q x.succ - c x) ^ 2) 0 * Fin.cases (-(2 * σ * (ρ - σ * (q 0 - a₀)))) (fun x => -(2 * (q x.succ - c x))) i

/-- The weight for a cone has continuous slopes. -/
theorem cone_cut (c : Fin n → ℝ) (a₀ σ ρ : ℝ) : Cut (cone c a₀ σ ρ) (cone₁ c a₀ σ ρ) where
  cont := by unfold cone; fun_prop
  cont₁ i := by
    unfold cone₁
    refine Fin.cases ?_ (fun x => ?_) i
    · simp only [Fin.cases_zero]; fun_prop
    · simp only [Fin.cases_succ]; fun_prop
  slope i q := by
    have co : ∀ j, HasDerivAt (fun t : ℝ => (q + t • along i) j) (along i j) 0 := fun j => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (along i j)).const_add (q j)
    have u := (((((co 0).sub_const a₀).const_mul σ).const_sub ρ).pow 2).sub (HasDerivAt.fun_sum (u := Finset.univ) fun (x : Fin n) _ => ((co x.succ).sub_const (c x)).pow 2)
    have p := (Strongweak.power_slope 0 _).comp (0 : ℝ) u
    refine p.congr_deriv ?_
    unfold cone₁
    refine Fin.cases ?_ (fun y => ?_) i
    · simp [along, Fin.succ_ne_zero]
      left; ring
    · simp [along, (Fin.succ_ne_zero y).symm, Pi.single_apply]

/-- A point that is far out is far from everything near the middle of another ball. -/
theorem far_out {f c : Fin n → ℝ} {ρ R : ℝ} (ρ0 : 0 ≤ ρ) (h : ∑ x, (f x - c x) ^ 2 < ρ ^ 2) (hc : R + ρ < √(∑ x, c x ^ 2)) : R < √(∑ x, f x ^ 2) := by
  set A := √(∑ x, f x ^ 2)
  have A0 : 0 ≤ A := Real.sqrt_nonneg _
  have A2 : A ^ 2 = ∑ x, f x ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_contra hR
  push_neg at hR
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f fun x => f x - c x
  have D0 : 0 ≤ ∑ x, (f x - c x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have b : |∑ x, f x * (f x - c x)| ≤ A * ρ := abs_le_of_sq_le_sq (by
    rw [mul_pow, A2]
    exact cs.trans (mul_le_mul_of_nonneg_left h.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (by positivity)
  have e : ∑ x, c x ^ 2 = ∑ x, f x ^ 2 - 2 * ∑ x, f x * (f x - c x) + ∑ x, (f x - c x) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have le : √(∑ x, c x ^ 2) ≤ A + ρ := Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [e, ← A2]
    nlinarith [neg_abs_le (∑ x, f x * (f x - c x))]⟩
  linarith

/-- **A state that is zero far out at one size is zero far out at all sizes, and the border moves at most as fast as the size.** -/
theorem outside (F : Firm α β m C B B₀) (κ0 : 0 < κ) (t : Twice φ φ₁ φ₂) (h : ∀ q, q 0 ∈ Icc α β → Holds κ B φ φ₂ 0 q) {a₀ R₀ : ℝ} (h₀ : a₀ ∈ Icc α β) (data : ∀ f : Fin n → ℝ, R₀ ^ 2 < ∑ x, f x ^ 2 → φ (join a₀ f) = 0 ∧ φ₁ 0 (join a₀ f) = 0) (R0 : 0 ≤ R₀)
    {q : Fin (n + 1) → ℝ} (hq : q 0 ∈ Icc α β) (out : R₀ + |q 0 - a₀| < √(∑ x : Fin n, q x.succ ^ 2)) : φ q = 0 ∧ ∀ i, φ₁ i q = 0 := by
  obtain ⟨σ, hσ, hend, inside⟩ := way h₀ hq
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ, c = fun x => q x.succ := ⟨_, rfl⟩
  have qc : join (q 0) c = q := by rw [hc]; exact join_all q
  have cx : ∀ x, q x.succ = c x := fun x => by rw [hc]
  simp only [cx] at out
  set T := |q 0 - a₀|
  have T0 : 0 ≤ T := abs_nonneg _
  obtain ⟨ρ, h1, h2⟩ := exists_between (show T < √(∑ x, c x ^ 2) - R₀ by linarith)
  have ρ0 : 0 < ρ := T0.trans_lt h1
  have ss : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have s' : ∀ s, ρ - σ * (a₀ + σ * s - a₀) = ρ - s := fun s => by linear_combination (-s) * ss
  have X := cone_cut c a₀ σ ρ
  have kc : IsCompact (Metric.closedBall c ρ) := isCompact_closedBall c ρ
  have wide : ∀ f ∉ Metric.closedBall c ρ, ρ ^ 2 < ∑ x, (f x - c x) ^ 2 := fun f hf => by
    rw [Metric.mem_closedBall, dist_pi_le_iff ρ0.le] at hf
    push_neg at hf
    obtain ⟨x, hx⟩ := hf
    rw [Real.dist_eq] at hx
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun x => (f x - c x) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
    show ρ ^ 2 < (f x - c x) ^ 2
    rw [← sq_abs (f x - c x)]
    exact pow_lt_pow_left₀ hx ρ0.le two_ne_zero
  have off : ∀ s ∈ Icc 0 T, ∀ f ∉ Metric.closedBall c ρ, cone c a₀ σ ρ (join (a₀ + σ * s) f) = 0 := fun s hs f hf => by
    have := wide f hf
    have l : (ρ - s) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by linarith [hs.2]) (by linarith [hs.1]) 2
    simp only [cone, join_zero, join_succ, s']
    rw [max_eq_right (by linarith), zero_pow two_ne_zero]
  have start : ∀ f, cone c a₀ σ ρ (join a₀ f) * dens κ B φ φ₁ (join a₀ f) = 0 := fun f => by
    by_cases hf : ∑ x, (f x - c x) ^ 2 < ρ ^ 2
    · have near : ∀ᶠ g in 𝓝 f, ∑ x, (g x - c x) ^ 2 < ρ ^ 2 := (isOpen_lt (by fun_prop) continuous_const).mem_nhds hf
      have z : ∀ g : Fin n → ℝ, ∑ x, (g x - c x) ^ 2 < ρ ^ 2 → φ (join a₀ g) = 0 ∧ φ₁ 0 (join a₀ g) = 0 := fun g hg => data g ((Real.lt_sqrt R0).mp (far_out ρ0.le hg (by linarith)))
      have z1 : ∀ i, φ₁ i (join a₀ f) = 0 := fun i => by
        refine Fin.cases (z f hf).2 (fun x => ?_) i
        have sl : HasDerivAt (fun t : ℝ => φ (join a₀ (f + t • along x))) (φ₁ x.succ (join a₀ f)) 0 := by simpa only [join_place] using t.slope x.succ (join a₀ f)
        exact slope_out (g := fun f => φ (join a₀ f)) sl (near.mono fun g hg => (z g hg).1)
      simp [dens, z1, (z f hf).1]
    · simp only [cone, join_zero, join_succ, sub_self, mul_zero, sub_zero]
      rw [max_eq_right (by linarith), zero_pow two_ne_zero, zero_mul]
  have le := passes F κ0 t (S := fun _ => 0) continuous_const X kc h T0 le_rfl hσ inside (fun s hs f hf => Or.inl (off s hs f hf)) (fun s _ f => by unfold cone; positivity) (fun s hs f => by
      simp only [cone₁, Fin.cases_zero, join_zero, join_succ, s']
      have := mul_nonneg (le_max_right ((ρ - s) ^ 2 - ∑ x : Fin n, (f x - c x) ^ 2) 0) (show 0 ≤ ρ - s by linarith [hs.2])
      nlinarith [this, ss]) (fun s hs f => by
      simp only [cone₁, Fin.cases_zero, Fin.cases_succ, join_zero, join_succ, s', mul_pow, neg_sq, ← Finset.mul_sum]
      rw [show σ ^ 2 = 1 by rw [sq, ss]]
      rcases le_total ((ρ - s) ^ 2 - ∑ x : Fin n, (f x - c x) ^ 2) 0 with u | u
      · rw [max_eq_right u]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith) (fun s _ => by simp)
  rw [hend] at le
  simp only [start, integral_zero, add_zero, mul_zero] at le
  have T1 : T ∈ Icc 0 T := ⟨T0, le_rfl⟩
  have offT := off T T1
  rw [hend] at offT
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun f hf => by rw [offT f hf, zero_mul]] at le
  have cont : Continuous fun f => cone c a₀ σ ρ (join (q 0) f) * dens κ B φ φ₁ (join (q 0) f) := by
    have := dens_cont (κ := κ) F.cont t.cont t.cont₁
    have := X.cont
    fun_prop
  have nn : 0 ≤ fun f => cone c a₀ σ ρ (join (q 0) f) * dens κ B φ φ₁ (join (q 0) f) := fun f => mul_nonneg (by unfold cone; positivity) (dens_low F φ φ₁ hq)
  have all := (Continuous.ae_eq_iff_eq volume cont continuous_const).mp ((integral_eq_zero_iff_of_nonneg nn (cont.integrable_of_hasCompactSupport (HasCompactSupport.intro kc fun f hf => by rw [offT f hf, zero_mul]))).mp (le_antisymm le (integral_nonneg nn)))
  have at' := congrFun all c
  have tip : 0 < cone c a₀ σ ρ (join (q 0) c) := by
    have e := s' T
    rw [hend] at e
    simp only [cone, join_zero, join_succ, sub_self, e]
    have : 0 < (ρ - T) ^ 2 := by have : 0 < ρ - T := by linarith
                                 positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, sub_zero]
    rw [max_eq_left this.le]; positivity
  have d0 : dens κ B φ φ₁ q = 0 := by
    have := (mul_eq_zero.mp at').resolve_left tip.ne'
    rwa [qc] at this
  have p1 := F.pos q hq (φ q)
  have p2 : 0 ≤ κ ^ 2 * ∑ i, ‖φ₁ i q‖ ^ 2 := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have p3 := mul_nonneg F.low.le (sq_nonneg ‖φ q‖)
  unfold dens at d0
  refine ⟨?_, fun i => ?_⟩
  · have : m * ‖φ q‖ ^ 2 = 0 := by linarith
    simpa [F.low.ne'] using this
  · have : κ ^ 2 * ∑ i, ‖φ₁ i q‖ ^ 2 = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left (by positivity)
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp this i (Finset.mem_univ i)
end

#print axioms join_zero
#print axioms join_succ
#print axioms join_all
#print axioms join_cont
#print axioms join_size
#print axioms join_place
#print axioms sum_slope
#print axioms slope_out
#print axioms place_none
#print axioms Twice.even
#print axioms dens_cont
#print axioms rise_cont
#print axioms dens_slope
#print axioms dens_low
#print axioms rise_is
#print axioms side
#print axioms point
#print axioms grows
#print axioms bounded
#print axioms way
#print axioms passes
#print axioms cone_cut
#print axioms far_out
#print axioms outside
end Fieldenergy
