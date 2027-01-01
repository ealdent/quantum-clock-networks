import Askedsizes
import Alltones

/- **The chances of all answers about the sizes of space add up.**

`Askedsizes` is about one answer. Here all momenta are taken together. For a window of the width `δ` the momenta `κ / q = π k / (2 δ)`, for all whole numbers `k`, are enough: they are the tones on an interval of the length `4 δ`. `unitOf κ δ k` is the unit `q` that belongs to `k`.

**What is proved.** At each place of the window the squares of the lengths of `part`, over all whole `k`, add up to what the window sees of the state (`all_at_place`). So they are the chances of a question whose answers exclude each other and leave nothing out. The same holds as an upper bound for finitely many answers over a range of places, if the window moves with the black hole of each answer (`over_places`, `whole_window`, `spread`). `add_up` adds the bounds of `Askedsizes` over all answers.

What this does not show. The places of the window are not exclusive: windows at places closer than `2 δ` overlap. So the places are added up as an average, with the weight of the window. -/
namespace Askedall
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Everyinside Askedsizes Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The unit of length along the tube that belongs to the answer `k`. The momentum that belongs to `c` is then `κ / q = π k / (2 δ)`. -/
noncomputable def unitOf (κ δ : ℝ) (k : ℤ) : ℝ := 2 * δ * κ / (Real.pi * k)

theorem unitOf_ne {κ δ : ℝ} (κ0 : 0 < κ) (δ0 : 0 < δ) {k : ℤ} (k0 : k ≠ 0) : unitOf κ δ k ≠ 0 := by
  have : (k : ℝ) ≠ 0 := by exact_mod_cast k0
  have := Real.pi_ne_zero
  unfold unitOf
  positivity

/-- The part of a state at the place `m` with the tone `k`. -/
noncomputable def part (δ c₀ c₁ : ℝ) (k : ℤ) (g : ℝ → ℝ) (m : ℝ) (F : ℝ → W) : W := ∫ c in c₀..c₁, turn (-(Real.pi * k / (2 * δ) * c)) • ((g (c - m) : ℂ) • F c)

theorem as_part {κ δ : ℝ} (κ0 : 0 < κ) (δ0 : 0 < δ) {k : ℤ} (k0 : k ≠ 0) (c₀ c₁ : ℝ) (g : ℝ → ℝ) (n s : ℝ) (F : ℝ → W) :
    ‖left κ (unitOf κ δ k) c₀ c₁ g n s F‖ = ‖part δ c₀ c₁ k g (n + unitOf κ δ k ^ 2 * s) F‖ := by
  have k1 : (k : ℝ) ≠ 0 := by exact_mod_cast k0
  have e : ∀ c, eye κ (unitOf κ δ k) g n s c • F c = turn (-(κ * (unitOf κ δ k * s))) • turn (-(Real.pi * k / (2 * δ) * c)) • ((g (c - (n + unitOf κ δ k ^ 2 * s)) : ℂ) • F c) := fun c => by
    have a : κ * -(c / unitOf κ δ k + unitOf κ δ k * s) = -(Real.pi * k / (2 * δ) * c) + -(κ * (unitOf κ δ k * s)) := by
      have : κ * (c / unitOf κ δ k) = Real.pi * k / (2 * δ) * c := by
        unfold unitOf
        field_simp
      linear_combination -this
    rw [eye, a, turn_add, smul_smul, smul_smul]
  unfold left part
  simp only [e]
  rw [intervalIntegral.integral_smul, norm_smul, turn_norm, one_mul]

theorem part_cont (δ c₀ c₁ : ℝ) (k : ℤ) {g : ℝ → ℝ} (gc : Continuous g) {F : ℝ → ℝ → W} (Fc : Continuous fun p : ℝ × ℝ => F p.1 p.2) : Continuous fun m => part δ c₀ c₁ k g m (F m) := by
  have a : Continuous fun p : ℝ × ℝ => turn (-(Real.pi * k / (2 * δ) * p.2)) := by
    have := (Lawstands.turn_cont 1).comp (by fun_prop : Continuous fun p : ℝ × ℝ => -(Real.pi * k / (2 * δ) * p.2))
    simpa using this
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun m c => turn (-(Real.pi * k / (2 * δ) * c)) • ((g (c - m) : ℂ) • F m c))
    (a.smul ((Complex.continuous_ofReal.comp (gc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 - p.1))).smul Fc)) _ _

variable [CompleteSpace W]

/-- **All answers for one place together.** The squares add up to at most what the window sees of the state. -/
theorem at_place {δ c₀ c₁ m : ℝ} (δ0 : 0 < δ) {g : ℝ → ℝ} (gc : Continuous g) (z : ∀ u, δ ≤ |u| → g u = 0) (low : c₀ + δ ≤ m) (high : m + δ ≤ c₁) {F : ℝ → W} (Fc : Continuous F) (K : Finset ℤ) :
    ∑ k ∈ K, ‖part δ c₀ c₁ k g m F‖ ^ 2 ≤ 4 * δ * ∫ c in c₀..c₁, g (c - m) ^ 2 * ‖F c‖ ^ 2 := by
  have c : Continuous fun c => (g (c - m) : ℂ) • F c := (Complex.continuous_ofReal.comp (gc.comp (by fun_prop))).smul Fc
  refine (Alltones.some_tones δ0 (by linarith) high c (fun c hc => by rw [z _ hc, Complex.ofReal_zero, zero_smul]) K).trans (le_of_eq ?_)
  congr 1
  refine intervalIntegral.integral_congr fun c _ => ?_
  show ‖(g (c - m) : ℂ) • F c‖ ^ 2 = _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **The chances of all answers.** They add up to what the window sees of the state. So one of the answers comes out. -/
theorem all_at_place {δ c₀ c₁ m : ℝ} (δ0 : 0 < δ) {g : ℝ → ℝ} (gc : Continuous g) (z : ∀ u, δ ≤ |u| → g u = 0) (low : c₀ + δ ≤ m) (high : m + δ ≤ c₁) {F : ℝ → W} (Fc : Continuous F) :
    HasSum (fun k : ℤ => 1 / (4 * δ) * ‖part δ c₀ c₁ k g m F‖ ^ 2) (∫ c in c₀..c₁, g (c - m) ^ 2 * ‖F c‖ ^ 2) := by
  have c : Continuous fun c => (g (c - m) : ℂ) • F c := (Complex.continuous_ofReal.comp (gc.comp (by fun_prop))).smul Fc
  have a := (Alltones.all_tones δ0 (show c₀ ≤ m - δ by linarith) high c (fun c hc => by rw [z _ hc, Complex.ofReal_zero, zero_smul])).mul_left (1 / (4 * δ))
  have e : ∫ c in c₀..c₁, ‖(g (c - m) : ℂ) • F c‖ ^ 2 = ∫ c in c₀..c₁, g (c - m) ^ 2 * ‖F c‖ ^ 2 := intervalIntegral.integral_congr fun c _ => by
    show ‖(g (c - m) : ℂ) • F c‖ ^ 2 = _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← mul_assoc, one_div_mul_cancel (by positivity), one_mul, e] at a
  exact a

omit [CompleteSpace W] in
/-- The places that an answer runs through stay in the range. -/
theorem shifted {a n₀ n₁ m₁ : ℝ} (a0 : 0 ≤ a) (n01 : n₀ ≤ n₁) (top : n₁ + a ≤ m₁) {φ : ℝ → ℝ} (φc : Continuous φ) (pos : ∀ m, 0 ≤ φ m) : ∫ n in n₀..n₁, φ (n + a) ≤ ∫ m in n₀..m₁, φ m := by
  rw [intervalIntegral.integral_comp_add_right]
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) top (Filter.Eventually.of_forall pos) (φc.intervalIntegrable _ _)

/-- All answers together, over a range of places. -/
theorem over_places {κ δ c₀ c₁ n₀ n₁ m₁ s : ℝ} (κ0 : 0 < κ) (δ0 : 0 < δ) (s0 : 0 ≤ s) (n01 : n₀ ≤ n₁) {g : ℝ → ℝ} (gc : Continuous g) (z : ∀ u, δ ≤ |u| → g u = 0) (low : c₀ + δ ≤ n₀) (high : m₁ + δ ≤ c₁)
    {F : ℝ → ℝ → W} (Fc : Continuous fun p : ℝ × ℝ => F p.1 p.2) {K : Finset ℤ} (K0 : ∀ k ∈ K, k ≠ 0) (top : ∀ k ∈ K, n₁ + unitOf κ δ k ^ 2 * s ≤ m₁) (m01 : n₀ ≤ m₁) :
    ∑ k ∈ K, ∫ n in n₀..n₁, ‖left κ (unitOf κ δ k) c₀ c₁ g n s (F (n + unitOf κ δ k ^ 2 * s))‖ ^ 2 ≤ 4 * δ * ∫ m in n₀..m₁, ∫ c in c₀..c₁, g (c - m) ^ 2 * ‖F m c‖ ^ 2 := by
  have pc : ∀ k : ℤ, Continuous fun m => ‖part δ c₀ c₁ k g m (F m)‖ ^ 2 := fun k => (part_cont δ c₀ c₁ k gc Fc).norm.pow 2
  have rc : Continuous fun m => ∫ c in c₀..c₁, g (c - m) ^ 2 * ‖F m c‖ ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun m c => g (c - m) ^ 2 * ‖F m c‖ ^ 2) (((gc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 - p.1)).pow 2).mul (Fc.norm.pow 2)) _ _
  calc _ ≤ ∑ k ∈ K, ∫ m in n₀..m₁, ‖part δ c₀ c₁ k g m (F m)‖ ^ 2 := Finset.sum_le_sum fun k hk => by
        simp only [as_part κ0 δ0 (K0 k hk)]
        exact shifted (a := unitOf κ δ k ^ 2 * s) (by positivity) n01 (top k hk) (pc k) fun m => by positivity
    _ = ∫ m in n₀..m₁, ∑ k ∈ K, ‖part δ c₀ c₁ k g m (F m)‖ ^ 2 := (intervalIntegral.integral_finset_sum fun k _ => (pc k).intervalIntegrable _ _).symm
    _ ≤ ∫ m in n₀..m₁, 4 * δ * ∫ c in c₀..c₁, g (c - m) ^ 2 * ‖F m c‖ ^ 2 :=
        intervalIntegral.integral_mono_on m01 ((continuous_finset_sum _ fun k _ => pc k).intervalIntegrable _ _) ((continuous_const.mul rc).intervalIntegrable _ _) fun m hm =>
          at_place δ0 gc z (by linarith [hm.1]) (by linarith [hm.2]) (row Fc m) K
    _ = _ := intervalIntegral.integral_const_mul _ _

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
/-- A window that is moved over a range sees each place at most as strongly as the whole window. -/
theorem whole_window {Γ : ℝ} {g : ℝ → ℝ} (hΓ : ∀ a b, a ≤ b → ∫ u in a..b, g u ^ 2 ≤ Γ) {n₀ m₁ : ℝ} (m01 : n₀ ≤ m₁) (c : ℝ) : ∫ m in n₀..m₁, g (c - m) ^ 2 ≤ Γ := by
  rw [intervalIntegral.integral_comp_sub_left fun u => g u ^ 2]
  exact hΓ _ _ (by linarith)

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
/-- If the part `F m` is at most `L` times the state inside of the window, all answers together have at most the weight `L ^ 2` times the one of the window and of the state. -/
theorem spread {δ Γ L N c₀ c₁ n₀ m₁ : ℝ} (Γ0 : 0 ≤ Γ) (c01 : c₀ ≤ c₁) (m01 : n₀ ≤ m₁) {g : ℝ → ℝ} (gc : Continuous g) (z : ∀ u, δ ≤ |u| → g u = 0) (hΓ : ∀ a b, a ≤ b → ∫ u in a..b, g u ^ 2 ≤ Γ)
    {F : ℝ → ℝ → W} (Fc : Continuous fun p : ℝ × ℝ => F p.1 p.2) {f : ℝ → W} (fc : Continuous f) (le : ∀ m ∈ Icc n₀ m₁, ∀ c ∈ Icc c₀ c₁, |c - m| < δ → ‖F m c‖ ≤ L * ‖f c‖) (hN : ∫ c in c₀..c₁, ‖f c‖ ^ 2 ≤ N) :
    ∫ m in n₀..m₁, ∫ c in c₀..c₁, g (c - m) ^ 2 * ‖F m c‖ ^ 2 ≤ L ^ 2 * Γ * N := by
  have g2 : Continuous fun p : ℝ × ℝ => g (p.2 - p.1) ^ 2 := (gc.comp (by fun_prop)).pow 2
  have A : Continuous fun p : ℝ × ℝ => g (p.2 - p.1) ^ 2 * ‖F p.1 p.2‖ ^ 2 := g2.mul (Fc.norm.pow 2)
  have B : Continuous fun p : ℝ × ℝ => g (p.2 - p.1) ^ 2 * (L ^ 2 * ‖f p.2‖ ^ 2) := g2.mul (continuous_const.mul ((fc.comp continuous_snd).norm.pow 2))
  have iA : Continuous fun m => ∫ c in c₀..c₁, g (c - m) ^ 2 * ‖F m c‖ ^ 2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun m c => g (c - m) ^ 2 * ‖F m c‖ ^ 2) A _ _
  have iB : Continuous fun m => ∫ c in c₀..c₁, g (c - m) ^ 2 * (L ^ 2 * ‖f c‖ ^ 2) := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun m c => g (c - m) ^ 2 * (L ^ 2 * ‖f c‖ ^ 2)) B _ _
  have n2 : Continuous fun c => ‖f c‖ ^ 2 := fc.norm.pow 2
  calc _ ≤ ∫ m in n₀..m₁, ∫ c in c₀..c₁, g (c - m) ^ 2 * (L ^ 2 * ‖f c‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on m01 (iA.intervalIntegrable _ _) (iB.intervalIntegrable _ _) fun m hm => intervalIntegral.integral_mono_on c01 ((row (f := fun m c => g (c - m) ^ 2 * ‖F m c‖ ^ 2) A m).intervalIntegrable _ _) ((row (f := fun m c => g (c - m) ^ 2 * (L ^ 2 * ‖f c‖ ^ 2)) B m).intervalIntegrable _ _) fun c hc => ?_
        rcases lt_or_ge |c - m| δ with h | h
        · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (le m hm c hc h) 2
        · rw [z _ h]
          simp
    _ = ∫ c in c₀..c₁, ∫ m in n₀..m₁, g (c - m) ^ 2 * (L ^ 2 * ‖f c‖ ^ 2) := swap_all (g := fun m c => g (c - m) ^ 2 * (L ^ 2 * ‖f c‖ ^ 2)) B _ _ _ _
    _ ≤ ∫ c in c₀..c₁, Γ * (L ^ 2 * ‖f c‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on c01 (Continuous.intervalIntegrable ?_ _ _) ((continuous_const.mul (continuous_const.mul n2)).intervalIntegrable _ _) fun c _ => ?_
        · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun c m => g (c - m) ^ 2 * (L ^ 2 * ‖f c‖ ^ 2)) (B.comp continuous_swap) _ _
        · rw [intervalIntegral.integral_mul_const]
          exact mul_le_mul_of_nonneg_right (whole_window hΓ m01 c) (by positivity)
    _ = L ^ 2 * Γ * ∫ c in c₀..c₁, ‖f c‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)

omit [CompleteSpace W] in
/-- What is left is continuous in the place and in the size of the sphere together. -/
theorem left_both {κ q c₀ c₁ : ℝ} {g : ℝ → ℝ} (gc : Continuous g) {F : ℝ × ℝ → ℝ → W} (Fc : Continuous fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) : Continuous fun p : ℝ × ℝ => left κ q c₀ c₁ g p.1 p.2 (F p) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (p : ℝ × ℝ) c => eye κ q g p.1 p.2 c • F p c)
    ((((Lawstands.turn_cont κ).comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => -(p.2 / q + q * p.1.2))).mul (Complex.continuous_ofReal.comp (gc.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => p.2 - (p.1.1 + q ^ 2 * p.1.2))))).smul Fc) _ _

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
/-- Adding up the bounds of all answers. -/
theorem add_up {ι : Type*} (K : Finset ι) {A O B : ι → ℝ → ℝ → ℝ} (Ac : ∀ k, Continuous fun p : ℝ × ℝ => A k p.1 p.2) (Oc : ∀ k, Continuous fun p : ℝ × ℝ => O k p.1 p.2) (Bc : ∀ k, Continuous fun p : ℝ × ℝ => B k p.1 p.2)
    {T t n₀ n₁ p u v x y α ω β : ℝ} (ht : t ∈ Icc 0 T) (p0 : 0 ≤ p) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (α0 : 0 ≤ α) (ω0 : 0 ≤ ω) (β0 : 0 ≤ β)
    (hA : ∀ s ∈ Icc 0 T, ∑ k ∈ K, ∫ n in n₀..n₁, A k n s ≤ α) (hO : ∀ s ∈ Icc 0 T, ∑ k ∈ K, ∫ n in n₀..n₁, O k n s ≤ ω) (hB : ∀ s ∈ Icc 0 T, ∑ k ∈ K, ∫ n in n₀..n₁, B k n s ≤ β) :
    ∑ k ∈ K, ∫ n in n₀..n₁, (p * A k n t + y * (p * A k n 0 + T * ∫ s in (0 : ℝ)..t, 3 * (u * A k n s + v * O k n s + x * B k n s))) ≤ p * α + y * (p * α + T * (T * (3 * (u * α + v * ω + x * β)))) := by
  have T0 : 0 ≤ T := ht.1.trans ht.2
  let S : ι → ℝ → ℝ → ℝ := fun k n s => 3 * (u * A k n s + v * O k n s + x * B k n s)
  have Sc : ∀ k, Continuous fun p : ℝ × ℝ => S k p.1 p.2 := fun k => continuous_const.mul (((continuous_const.mul (Ac k)).add (continuous_const.mul (Oc k))).add (continuous_const.mul (Bc k)))
  have iS : ∀ k, Continuous fun n => ∫ s in (0 : ℝ)..t, S k n s := fun k => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (Sc k) _ _
  have iS' : ∀ k, Continuous fun s => ∫ n in n₀..n₁, S k n s := fun k => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s n => S k n s) ((Sc k).comp continuous_swap) _ _
  have one : ∀ k s, IntervalIntegrable (fun n => A k n s) volume n₀ n₁ := fun k s => (col (Ac k) s).intervalIntegrable _ _
  have e : ∀ k, ∫ n in n₀..n₁, (p * A k n t + y * (p * A k n 0 + T * ∫ s in (0 : ℝ)..t, S k n s)) = p * (∫ n in n₀..n₁, A k n t) + y * (p * (∫ n in n₀..n₁, A k n 0) + T * ∫ s in (0 : ℝ)..t, ∫ n in n₀..n₁, S k n s) := fun k => by
    have j1 : IntervalIntegrable (fun n => p * A k n t) volume n₀ n₁ := (one k t).const_mul p
    have j2 : IntervalIntegrable (fun n => p * A k n 0) volume n₀ n₁ := (one k 0).const_mul p
    have j3 : IntervalIntegrable (fun n => T * ∫ s in (0 : ℝ)..t, S k n s) volume n₀ n₁ := (continuous_const.mul (iS k)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add j1 ((j2.add j3).const_mul y), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_add j2 j3, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, swap_all (Sc k)]
  have f : ∑ k ∈ K, ∫ s in (0 : ℝ)..t, ∫ n in n₀..n₁, S k n s ≤ T * (3 * (u * α + v * ω + x * β)) := by
    rw [← intervalIntegral.integral_finset_sum fun k _ => (iS' k).intervalIntegrable _ _]
    calc _ ≤ ∫ s in (0 : ℝ)..t, 3 * (u * α + v * ω + x * β) := by
          refine intervalIntegral.integral_mono_on ht.1 ((continuous_finset_sum _ fun k _ => iS' k).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun s hs => ?_
          have sT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
          have g : ∀ k, ∫ n in n₀..n₁, S k n s = 3 * (u * (∫ n in n₀..n₁, A k n s) + v * (∫ n in n₀..n₁, O k n s) + x * ∫ n in n₀..n₁, B k n s) := fun k => by
            have j1 : IntervalIntegrable (fun n => u * A k n s) volume n₀ n₁ := (one k s).const_mul u
            have j2 : IntervalIntegrable (fun n => v * O k n s) volume n₀ n₁ := ((col (Oc k) s).intervalIntegrable _ _).const_mul v
            have j3 : IntervalIntegrable (fun n => x * B k n s) volume n₀ n₁ := ((col (Bc k) s).intervalIntegrable _ _).const_mul x
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (j1.add j2) j3, intervalIntegral.integral_add j1 j2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          simp only [g]
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          have a := mul_le_mul_of_nonneg_left (hA s sT) u0
          have b := mul_le_mul_of_nonneg_left (hO s sT) v0
          have c := mul_le_mul_of_nonneg_left (hB s sT) x0
          linarith
      _ = t * (3 * (u * α + v * ω + x * β)) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right ht.2 (by positivity)
  show ∑ k ∈ K, ∫ n in n₀..n₁, (p * A k n t + y * (p * A k n 0 + T * ∫ s in (0 : ℝ)..t, S k n s)) ≤ _
  simp only [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have a := mul_le_mul_of_nonneg_left (hA t ht) p0
  have b := mul_le_mul_of_nonneg_left (hA 0 (left_mem_Icc.mpr T0)) p0
  have c := mul_le_mul_of_nonneg_left f T0
  have d := mul_le_mul_of_nonneg_left (add_le_add b c) y0
  exact add_le_add a d

#print axioms unitOf_ne
#print axioms as_part
#print axioms part_cont
#print axioms at_place
#print axioms all_at_place
#print axioms shifted
#print axioms over_places
#print axioms whole_window
#print axioms spread
#print axioms left_both
#print axioms add_up
end Askedall
