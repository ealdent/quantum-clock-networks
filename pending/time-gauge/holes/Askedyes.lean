import Askedhole

/- **In every state without time inside of a black hole, what the first size shows as quick waves is, for questions about the content, a mixture of black holes.**

**What is proved** (`every_question`). `Ψ` is any solution of the equation without time. At the size `t` of the sphere ask any question `B` about the content, and see the other size `c` of space through a window in a range of places. The chance for yes is the one of a mixture. The mixture has one black hole for each momentum `k` and each place. In each of them the content begins in the state that the same answer leaves at the first size of the sphere, and then it follows Schrödinger's equation in this black hole.

The error has two parts. The first one is at most `C N (δ + 1 / (κ δ ^ 2))`. It goes to zero for large `κ` if `δ` is chosen well. The second one is the chance that the momentum is not one of those in `K`. It can be read off from the state. If all of the state comes from quick waves at the first size, with units below the largest one in `K`, it is small. If the edges have no quick waves, it is almost everything, and then the theorem says nothing.

So nothing has to be put into the state by hand to find time in it. This is the difference from `Mixedinside`, where the edges of the state are a sum of finitely many quick waves.

What this does not show. The mixture is found for a question that sees the sizes through a window of the width `δ`. Questions that are as fine as `1 / κ` are not treated here. See `Finely`, `Sumshows` and `Clockapart` for them. Nothing prefers one direction of time. Units `q < 0` belong to a sphere that grows. -/
namespace Askedyes
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Everyinside Timeinside Bodyinside Askedsizes Askedall Askedevery Askedhole Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem part_clm [CompleteSpace W] (δ c₀ c₁ : ℝ) (k : ℤ) {g : ℝ → ℝ} (gc : Continuous g) (m : ℝ) (B : W →L[ℂ] W) {F : ℝ → W} (Fc : Continuous F) : part δ c₀ c₁ k g m (fun c => B (F c)) = B (part δ c₀ c₁ k g m F) := by
  have a : Continuous fun c => turn (-(Real.pi * k / (2 * δ) * c)) • ((g (c - m) : ℂ) • F c) := by
    have := (Lawstands.turn_cont 1).comp (by fun_prop : Continuous fun c : ℝ => -(Real.pi * k / (2 * δ) * c))
    have t : Continuous fun c => turn (-(Real.pi * k / (2 * δ) * c)) := by simpa using this
    exact t.smul ((Complex.continuous_ofReal.comp (gc.comp (by fun_prop))).smul Fc)
  unfold part
  rw [← B.intervalIntegral_comp_comm (a.intervalIntegrable _ _)]
  simp only [map_smul]

/-- **The answers that are left out.** For a question `B` about the content, they count for at most their own chance. -/
theorem left_out [CompleteSpace W] {δ c₀ c₁ m : ℝ} (δ0 : 0 < δ) {g : ℝ → ℝ} (gc : Continuous g) (z : ∀ u, δ ≤ |u| → g u = 0) (low : c₀ + δ ≤ m) (high : m + δ ≤ c₁) {F : ℝ → W} (Fc : Continuous F) (K : Finset ℤ) (B : W →L[ℂ] W) :
    |(∫ c in c₀..c₁, g (c - m) ^ 2 * ‖B (F c)‖ ^ 2) - ∑ k ∈ K, 1 / (4 * δ) * ‖B (part δ c₀ c₁ k g m F)‖ ^ 2| ≤ ‖B‖ ^ 2 * ((∫ c in c₀..c₁, g (c - m) ^ 2 * ‖F c‖ ^ 2) - ∑ k ∈ K, 1 / (4 * δ) * ‖part δ c₀ c₁ k g m F‖ ^ 2) := by
  have a := all_at_place δ0 gc z low high (F := fun c => B (F c)) (B.continuous.comp Fc)
  simp only [part_clm δ c₀ c₁ _ gc m B Fc] at a
  have b := (all_at_place δ0 gc z low high Fc).mul_left (‖B‖ ^ 2)
  have d4 : 0 ≤ 1 / (4 * δ) := by positivity
  have le : ∀ k : ℤ, 1 / (4 * δ) * ‖B (part δ c₀ c₁ k g m F)‖ ^ 2 ≤ ‖B‖ ^ 2 * (1 / (4 * δ) * ‖part δ c₀ c₁ k g m F‖ ^ 2) := fun k => by
    have := pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm (part δ c₀ c₁ k g m F)) 2
    rw [mul_pow] at this
    calc _ ≤ 1 / (4 * δ) * (‖B‖ ^ 2 * ‖part δ c₀ c₁ k g m F‖ ^ 2) := mul_le_mul_of_nonneg_left this d4
      _ = _ := by ring
  have s1 := sum_le_hasSum K (fun k _ => by positivity) a
  have s2 := sum_le_hasSum K (fun k _ => sub_nonneg.mpr (le k)) (b.sub a)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at s2
  rw [abs_of_nonneg (by linarith), mul_sub]
  linarith

/-- Two states that are close answer every question almost alike. -/
theorem alike (B : W →L[ℂ] W) {x v : W} {b y : ℝ} (y0 : 0 < y) (near : ‖x - v‖ ^ 2 ≤ b) : |‖B x‖ ^ 2 - ‖B v‖ ^ 2| ≤ ‖B‖ ^ 2 * (y * (‖x‖ ^ 2 + ‖v‖ ^ 2) + b / (2 * y)) := by
  have B0 := norm_nonneg B
  have p : |‖B x‖ - ‖B v‖| ≤ ‖B‖ * ‖x - v‖ := (abs_norm_sub_norm_le _ _).trans (by rw [← map_sub]; exact B.le_opNorm _)
  have q : ‖B x‖ + ‖B v‖ ≤ ‖B‖ * (‖x‖ + ‖v‖) := by rw [mul_add]; exact add_le_add (B.le_opNorm _) (B.le_opNorm _)
  have e : ‖B x‖ ^ 2 - ‖B v‖ ^ 2 = (‖B x‖ + ‖B v‖) * (‖B x‖ - ‖B v‖) := by ring
  have r : (‖x‖ + ‖v‖) * ‖x - v‖ ≤ y * (‖x‖ ^ 2 + ‖v‖ ^ 2) + b / (2 * y) := by
    have s := sq_nonneg (y * (‖x‖ + ‖v‖) - ‖x - v‖)
    have t := sq_nonneg (‖x‖ - ‖v‖)
    have b2 : y * (‖x‖ ^ 2 + ‖v‖ ^ 2) + b / (2 * y) = (2 * y ^ 2 * (‖x‖ ^ 2 + ‖v‖ ^ 2) + b) / (2 * y) := by field_simp
    rw [b2, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg y) t]
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ ‖B‖ * (‖x‖ + ‖v‖) * (‖B‖ * ‖x - v‖) := mul_le_mul q p (abs_nonneg _) (by positivity)
    _ = ‖B‖ ^ 2 * ((‖x‖ + ‖v‖) * ‖x - v‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left r (sq_nonneg _)

/-- A range of places at the size `t` comes from a range of paths. -/
theorem moved {a m₀ m₁ n₀ n₁ : ℝ} (m01 : m₀ ≤ m₁) (low : n₀ + a ≤ m₀) (high : m₁ ≤ n₁) (a0 : 0 ≤ a) {φ : ℝ → ℝ} (φc : ContinuousOn φ (Icc n₀ n₁)) (pos : ∀ n ∈ Icc n₀ n₁, 0 ≤ φ n) : ∫ m in m₀..m₁, φ (m - a) ≤ ∫ n in n₀..n₁, φ n := by
  rw [intervalIntegral.integral_comp_sub_right]
  have n01 : n₀ ≤ n₁ := by linarith
  refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) ?_ (φc.intervalIntegrable_of_Icc n01)
  exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun n hn => pos n (Ioc_subset_Icc_self hn))

variable [CompleteSpace W]

theorem weigh_cont {c₀ c₁ : ℝ} {g : ℝ → ℝ} (gc : Continuous g) {f : ℝ → ℝ} (fc : Continuous f) : Continuous fun m => ∫ c in c₀..c₁, g (c - m) ^ 2 * f c :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun m c => g (c - m) ^ 2 * f c) (((gc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 - p.1)).pow 2).mul (fc.comp continuous_snd)) _ _

/-- The answers that are left out, for a whole range of places. -/
theorem left_out_all {δ c₀ c₁ m₀ m₁ : ℝ} (δ0 : 0 < δ) (m01 : m₀ ≤ m₁) {g : ℝ → ℝ} (gc : Continuous g) (z : ∀ u, δ ≤ |u| → g u = 0) (low : c₀ + δ ≤ m₀) (high : m₁ + δ ≤ c₁) {F : ℝ → W} (Fc : Continuous F) (K : Finset ℤ) (B : W →L[ℂ] W) :
    |(∫ m in m₀..m₁, ∫ c in c₀..c₁, g (c - m) ^ 2 * ‖B (F c)‖ ^ 2) - ∑ k ∈ K, 1 / (4 * δ) * ∫ m in m₀..m₁, ‖B (part δ c₀ c₁ k g m F)‖ ^ 2| ≤
      ‖B‖ ^ 2 * ((∫ m in m₀..m₁, ∫ c in c₀..c₁, g (c - m) ^ 2 * ‖F c‖ ^ 2) - ∑ k ∈ K, 1 / (4 * δ) * ∫ m in m₀..m₁, ‖part δ c₀ c₁ k g m F‖ ^ 2) := by
  have pc : ∀ k : ℤ, Continuous fun m => part δ c₀ c₁ k g m F := fun k => part_cont δ c₀ c₁ k gc (F := fun _ => F) (Fc.comp continuous_snd)
  have one : ∀ A : W →L[ℂ] W, (∫ m in m₀..m₁, ∫ c in c₀..c₁, g (c - m) ^ 2 * ‖A (F c)‖ ^ 2) - ∑ k ∈ K, 1 / (4 * δ) * ∫ m in m₀..m₁, ‖A (part δ c₀ c₁ k g m F)‖ ^ 2 =
      ∫ m in m₀..m₁, ((∫ c in c₀..c₁, g (c - m) ^ 2 * ‖A (F c)‖ ^ 2) - ∑ k ∈ K, 1 / (4 * δ) * ‖A (part δ c₀ c₁ k g m F)‖ ^ 2) := fun A => by
    have i : ∀ k : ℤ, Continuous fun m => 1 / (4 * δ) * ‖A (part δ c₀ c₁ k g m F)‖ ^ 2 := fun k => continuous_const.mul ((A.continuous.comp (pc k)).norm.pow 2)
    have j : IntervalIntegrable (fun m => ∫ c in c₀..c₁, g (c - m) ^ 2 * ‖A (F c)‖ ^ 2) volume m₀ m₁ := (weigh_cont gc (f := fun c => ‖A (F c)‖ ^ 2) ((A.continuous.comp Fc).norm.pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub j ((continuous_finset_sum _ fun k _ => i k).intervalIntegrable _ _), intervalIntegral.integral_finset_sum fun k _ => (i k).intervalIntegrable _ _]
    simp only [intervalIntegral.integral_const_mul]
  have c : ∀ A : W →L[ℂ] W, Continuous fun m => (∫ c in c₀..c₁, g (c - m) ^ 2 * ‖A (F c)‖ ^ 2) - ∑ k ∈ K, 1 / (4 * δ) * ‖A (part δ c₀ c₁ k g m F)‖ ^ 2 := fun A =>
    (weigh_cont gc ((A.continuous.comp Fc).norm.pow 2)).sub (continuous_finset_sum _ fun k _ => continuous_const.mul ((A.continuous.comp (pc k)).norm.pow 2))
  have e1 := one B
  have e2 := one (ContinuousLinearMap.id ℂ W)
  simp only [ContinuousLinearMap.id_apply] at e2
  have c2 := c (ContinuousLinearMap.id ℂ W)
  simp only [ContinuousLinearMap.id_apply] at c2
  rw [e1, e2, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs m01).trans (intervalIntegral.integral_mono_on m01 ((c B).abs.intervalIntegrable _ _) ((continuous_const.mul c2).intervalIntegrable _ _) fun m hm => ?_)
  exact left_out δ0 gc z (by linarith [hm.1]) (by linarith [hm.2]) Fc K B

/-- The part with the tone `k` and what is left for the answer `k` have the same length, also after a question `B`. -/
theorem same_length {κ δ : ℝ} (κ0 : 0 < κ) (δ0 : 0 < δ) {k : ℤ} (k0 : k ≠ 0) (c₀ c₁ : ℝ) {g : ℝ → ℝ} (gc : Continuous g) (m s : ℝ) {F : ℝ → W} (Fc : Continuous F) (B : W →L[ℂ] W) :
    ‖B (part δ c₀ c₁ k g m F)‖ = ‖B (left κ (unitOf κ δ k) c₀ c₁ g (m - unitOf κ δ k ^ 2 * s) s F)‖ := by
  rw [← part_clm δ c₀ c₁ k gc m B Fc, ← left_clm κ _ c₀ c₁ gc _ s B Fc, as_part κ0 δ0 k0, sub_add_cancel]

/-- The answers that are kept: each one may be replaced by the life that Schrödinger's equation gives. -/
theorem kept_all {κ δ c₀ c₁ n₀ n₁ m₀ m₁ Q T t y α β : ℝ} (κ0 : 0 < κ) (δ0 : 0 < δ) (y0 : 0 < y) (m01 : m₀ ≤ m₁) (ht : t ∈ Icc 0 T) (low : n₀ + Q ^ 2 * T ≤ m₀) (high : m₁ ≤ n₁) {g : ℝ → ℝ} (gc : Continuous g)
    {Ψ : ℝ → ℝ → W} (Ψc : Continuous fun p : ℝ × ℝ => Ψ p.1 p.2) {K : Finset ℤ} (hK : ∀ k ∈ K, k ≠ 0 ∧ |unitOf κ δ k| ≤ Q) {b : ℤ → ℝ → ℝ} (bc : ∀ k, Continuous (b k)) {v : ℤ → ℝ → W} (vc : ∀ k ∈ K, ContinuousOn (v k) (Icc n₀ n₁))
    (near : ∀ k ∈ K, ∀ n ∈ Icc n₀ n₁, ‖left κ (unitOf κ δ k) c₀ c₁ g n t (Ψ t) - v k n‖ ^ 2 ≤ b k n) (long : ∀ k ∈ K, ∀ n ∈ Icc n₀ n₁, ‖v k n‖ ^ 2 ≤ Real.exp 1 * ‖left κ (unitOf κ δ k) c₀ c₁ g n 0 (Ψ 0)‖ ^ 2)
    (sum : ∀ s ∈ Icc 0 T, ∑ k ∈ K, ∫ n in n₀..n₁, ‖left κ (unitOf κ δ k) c₀ c₁ g n s (Ψ s)‖ ^ 2 ≤ 4 * δ * α) (sumb : ∑ k ∈ K, ∫ n in n₀..n₁, b k n ≤ 4 * δ * β) (B : W →L[ℂ] W) :
    |(∑ k ∈ K, 1 / (4 * δ) * ∫ m in m₀..m₁, ‖B (part δ c₀ c₁ k g m (Ψ t))‖ ^ 2) - ∑ k ∈ K, 1 / (4 * δ) * ∫ m in m₀..m₁, ‖B (v k (m - unitOf κ δ k ^ 2 * t))‖ ^ 2| ≤ ‖B‖ ^ 2 * (y * (α + Real.exp 1 * α) + β / (2 * y)) := by
  have Fc := row Ψc t
  have T0 : 0 ≤ T := ht.1.trans ht.2
  have n01 : n₀ ≤ n₁ := by
    have : 0 ≤ Q ^ 2 * T := by positivity
    linarith
  have d4 : 0 < 4 * δ := by positivity
  have lc : ∀ k s, Continuous fun n => ‖left κ (unitOf κ δ k) c₀ c₁ g n s (Ψ s)‖ ^ 2 := fun k s => col (f := fun n s => ‖left κ (unitOf κ δ k) c₀ c₁ g n s (Ψ s)‖ ^ 2) (plain_cont gc Ψc) s
  let φ : ℤ → ℝ → ℝ := fun k n => ‖B‖ ^ 2 * (y * (‖left κ (unitOf κ δ k) c₀ c₁ g n t (Ψ t)‖ ^ 2 + Real.exp 1 * ‖left κ (unitOf κ δ k) c₀ c₁ g n 0 (Ψ 0)‖ ^ 2) + b k n / (2 * y))
  have φc : ∀ k, Continuous (φ k) := fun k => continuous_const.mul ((continuous_const.mul ((lc k t).add (continuous_const.mul (lc k 0)))).add ((bc k).div_const _))
  have point : ∀ k ∈ K, ∀ n ∈ Icc n₀ n₁, |‖B (left κ (unitOf κ δ k) c₀ c₁ g n t (Ψ t))‖ ^ 2 - ‖B (v k n)‖ ^ 2| ≤ φ k n := fun k hk n hn => by
    refine (alike B y0 (near k hk n hn)).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have := mul_le_mul_of_nonneg_left (long k hk n hn) y0.le
    linarith
  have each : ∀ k ∈ K, |(∫ m in m₀..m₁, ‖B (part δ c₀ c₁ k g m (Ψ t))‖ ^ 2) - ∫ m in m₀..m₁, ‖B (v k (m - unitOf κ δ k ^ 2 * t))‖ ^ 2| ≤ ∫ n in n₀..n₁, φ k n := fun k hk => by
    set a := unitOf κ δ k ^ 2 * t with ha
    have a0 : 0 ≤ a := mul_nonneg (sq_nonneg _) ht.1
    have a1 : a ≤ Q ^ 2 * T := by
      refine mul_le_mul ?_ ht.2 ht.1 (sq_nonneg Q)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK k hk).2 2
    have into : ∀ m ∈ Icc m₀ m₁, m - a ∈ Icc n₀ n₁ := fun m hm => ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have p1 : ∀ m, ‖B (part δ c₀ c₁ k g m (Ψ t))‖ ^ 2 = ‖B (left κ (unitOf κ δ k) c₀ c₁ g (m - a) t (Ψ t))‖ ^ 2 := fun m => by rw [same_length κ0 δ0 (hK k hk).1 c₀ c₁ gc m t Fc B]
    have c1 : ContinuousOn (fun n => ‖B (v k n)‖ ^ 2) (Icc n₀ n₁) := (B.continuous.comp_continuousOn (vc k hk)).norm.pow 2
    have sh : ContinuousOn (fun m => m - a) (Icc m₀ m₁) := by fun_prop
    have i1 : IntervalIntegrable (fun m => ‖B (part δ c₀ c₁ k g m (Ψ t))‖ ^ 2) volume m₀ m₁ := ((B.continuous.comp (part_cont δ c₀ c₁ k gc (F := fun _ => Ψ t) (Fc.comp continuous_snd))).norm.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun m => ‖B (v k (m - a))‖ ^ 2) volume m₀ m₁ := (c1.comp sh into).intervalIntegrable_of_Icc m01
    rw [← intervalIntegral.integral_sub i1 i2]
    refine (intervalIntegral.abs_integral_le_integral_abs m01).trans (le_trans ?_ (moved (a := a) (φ := φ k) m01 (by linarith) high a0 (φc k).continuousOn fun n hn => (abs_nonneg _).trans (point k hk n hn)))
    refine intervalIntegral.integral_mono_on m01 (i1.sub i2).abs (((φc k).comp (by fun_prop : Continuous fun m : ℝ => m - a)).intervalIntegrable _ _) fun m hm => ?_
    rw [p1]
    exact point k hk _ (into m hm)
  have tot : ∑ k ∈ K, ∫ n in n₀..n₁, φ k n ≤ 4 * δ * (‖B‖ ^ 2 * (y * (α + Real.exp 1 * α) + β / (2 * y))) := by
    have e : ∀ k, ∫ n in n₀..n₁, φ k n = ‖B‖ ^ 2 * (y * ((∫ n in n₀..n₁, ‖left κ (unitOf κ δ k) c₀ c₁ g n t (Ψ t)‖ ^ 2) + Real.exp 1 * ∫ n in n₀..n₁, ‖left κ (unitOf κ δ k) c₀ c₁ g n 0 (Ψ 0)‖ ^ 2) + (∫ n in n₀..n₁, b k n) / (2 * y)) := fun k => by
      have j1 : IntervalIntegrable (fun n => ‖left κ (unitOf κ δ k) c₀ c₁ g n t (Ψ t)‖ ^ 2) volume n₀ n₁ := (lc k t).intervalIntegrable _ _
      have j2 : IntervalIntegrable (fun n => Real.exp 1 * ‖left κ (unitOf κ δ k) c₀ c₁ g n 0 (Ψ 0)‖ ^ 2) volume n₀ n₁ := ((lc k 0).intervalIntegrable _ _).const_mul _
      have j3 : IntervalIntegrable (fun n => b k n / (2 * y)) volume n₀ n₁ := ((bc k).intervalIntegrable _ _).div_const _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((j1.add j2).const_mul y) j3, intervalIntegral.integral_const_mul, intervalIntegral.integral_add j1 j2, intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
    simp only [e]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    have s1 := sum t ht
    have s2 := mul_le_mul_of_nonneg_left (sum 0 (left_mem_Icc.mpr T0)) (Real.exp_pos 1).le
    have s3 := mul_le_mul_of_nonneg_left (add_le_add s1 s2) y0.le
    have s4 := div_le_div_of_nonneg_right sumb (by positivity : 0 ≤ 2 * y)
    calc _ ≤ ‖B‖ ^ 2 * (y * (4 * δ * α + Real.exp 1 * (4 * δ * α)) + 4 * δ * β / (2 * y)) := mul_le_mul_of_nonneg_left (add_le_add s3 s4) (sq_nonneg _)
      _ = _ := by ring
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr d4), ← Finset.sum_sub_distrib]
  calc _ ≤ 1 / (4 * δ) * (4 * δ * (‖B‖ ^ 2 * (y * (α + Real.exp 1 * α) + β / (2 * y)))) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum each).trans tot)) (one_div_pos.mpr d4).le
    _ = _ := by rw [← mul_assoc, one_div_mul_cancel d4.ne', one_mul]

/-- **Every state without time inside of a black hole is a mixture of black holes for every question about the content.** The state `Ψ` is any solution of the equation without time, and nothing is asked of its edges. At the size `t` of the sphere one asks a question `B` about the content, and for a place `c` in the range from `m₀` to `m₁`, seen through a window of the width `δ`. The first integral is the chance for yes.

The sum over `k ∈ K` and over the places is a mixture of black holes. The answer `k` gives the unit `q = unitOf κ δ k` of length along the tube, and the place gives the path. In each of these black holes the content is in the state `v`. This is what Schrödinger's equation makes, in this black hole, from the state that the same answer leaves at the first size of the sphere.

The two chances differ by at most `‖B‖ ^ 2` times the following. The first term is `C N (δ + 1 / (κ δ ^ 2))`, where `N` is the largest weight of the state at one size of the sphere. `C` depends neither on `κ` and `δ` nor on the state or the question. The second term is the chance that the answer is not one of the black holes in `K`. All units with `|q| ≤ Q` may be in `K`, so it is the chance of the slow waves. -/
theorem every_question {h h₁ h₂ : ℝ → ℝ → W →L[ℂ] W} (wi : Timeinside.Within h h₁ h₂) {T c₀ c₁ n₀ n₁ m₀ m₁ Q : ℝ} (T0 : 0 < T) (c0 : 0 < c₀) (near : c₀ < n₀) (far : n₁ + Q ^ 2 * T < c₁) (low : n₀ + Q ^ 2 * T ≤ m₀) (m01 : m₀ ≤ m₁) (high : m₁ ≤ n₁)
    {w w₁ w₂ : ℝ → ℝ} (W1 : Window 1 w w₁ w₂) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∀ κ δ, 0 < κ → 0 < δ → δ ≤ δ₀ → ∀ Ψ G : ℝ → ℝ → W, Timeless κ h T c₀ c₁ Ψ G → ∀ N, (∀ s ∈ Icc 0 T, ∫ c in c₀..c₁, ‖Ψ s c‖ ^ 2 ≤ N) →
      ∀ t ∈ Icc 0 T, ∀ K : Finset ℤ, (∀ k ∈ K, k ≠ 0 ∧ |unitOf κ δ k| ≤ Q) → ∀ v : ℤ → ℝ → ℝ → W,
        (∀ k ∈ K, ∀ n ∈ Icc n₀ n₁, v k n 0 = left κ (unitOf κ δ k) c₀ c₁ (sight w δ) n 0 (Ψ 0) ∧ ∀ s ∈ Icc 0 T, HasDerivAt (v k n) (-(Complex.I • unitOf κ δ k • h s (n + unitOf κ δ k ^ 2 * s) (v k n s))) s) →
        (∀ k ∈ K, ContinuousOn (fun n => v k n t) (Icc n₀ n₁)) → ∀ B : W →L[ℂ] W,
        |(∫ m in m₀..m₁, ∫ c in c₀..c₁, sight w δ (c - m) ^ 2 * ‖B (Ψ t c)‖ ^ 2) - ∑ k ∈ K, 1 / (4 * δ) * ∫ m in m₀..m₁, ‖B (v k (m - unitOf κ δ k ^ 2 * t) t)‖ ^ 2| ≤
          ‖B‖ ^ 2 * (C * N * (δ + 1 / (κ * δ ^ 2)) + ((∫ m in m₀..m₁, ∫ c in c₀..c₁, sight w δ (c - m) ^ 2 * ‖Ψ t c‖ ^ 2) - ∑ k ∈ K, 1 / (4 * δ) * ∫ m in m₀..m₁, ‖part δ c₀ c₁ k (sight w δ) m (Ψ t)‖ ^ 2)) := by
  have QT : 0 ≤ Q ^ 2 * T := by positivity
  have n01 : n₀ ≤ n₁ := by linarith
  have c01 : c₀ ≤ c₁ := by linarith
  obtain ⟨C, δ₀, C0, δp, main⟩ := every_answer wi T0 c0 near n01 far W1
  have A0 : 0 ≤ ∫ u in (-1 : ℝ)..1, w u ^ 2 := intervalIntegral.integral_nonneg (by norm_num) fun u _ => sq_nonneg _
  set A := ∫ u in (-1 : ℝ)..1, w u ^ 2 with hA
  have e0 := Real.exp_pos 1
  refine ⟨A * (1 + Real.exp 1) + C / 2, min δ₀ (min (n₀ - c₀) (c₁ - (n₁ + Q ^ 2 * T))), by positivity, lt_min δp (lt_min (by linarith) (by linarith)), fun κ δ κ0 δ0 small Ψ G so N hN t ht K hK v hv vc B => ?_⟩
  have δ1 : δ ≤ δ₀ := small.trans (min_le_left _ _)
  have δ2 : δ ≤ n₀ - c₀ := small.trans ((min_le_right _ _).trans (min_le_left _ _))
  have δ3 : δ ≤ c₁ - (n₁ + Q ^ 2 * T) := small.trans ((min_le_right _ _).trans (min_le_right _ _))
  have sw := sight_window W1 δ0
  obtain ⟨b, bc, near', sumb⟩ := main κ δ κ0 δ0 δ1 Ψ G so N hN t ht K hK
  set x := 1 / (κ * δ ^ 2) with hx
  have x0 : 0 < x := by positivity
  have y0 : 0 < δ + x := by positivity
  have N0 : 0 ≤ N := (intervalIntegral.integral_nonneg c01 fun c _ => by positivity).trans (hN 0 (left_mem_Icc.mpr T0.le))
  have sumb' : ∑ k ∈ K, ∫ n in n₀..n₁, b k n ≤ 4 * δ * (C * N * (δ ^ 2 + x ^ 2)) := by
    have e : 1 / (κ * δ ^ 2) ^ 2 = x ^ 2 := by rw [hx, div_pow, one_pow]
    rw [e, one_div, inv_mul_le_iff₀ (by positivity)] at sumb
    exact sumb
  have sum : ∀ s ∈ Icc 0 T, ∑ k ∈ K, ∫ n in n₀..n₁, ‖left κ (unitOf κ δ k) c₀ c₁ (sight w δ) n s (Ψ s)‖ ^ 2 ≤ 4 * δ * (A * N) := fun s hs => by
    have := seen (F := fun _ => Ψ s) (L := 1) (T := T) (Q := Q) κ0 δ0 c01 n01 (by linarith) (by linarith) sw.c sw.zero A0 (fun a b ab => sight_weight W1.c W1.zero δ0 ab) hK hs (row so.whole s) (hN s hs) ((row so.whole s).comp continuous_snd) fun m _ c _ _ => by rw [one_mul]
    rwa [one_pow, one_mul] at this
  have long : ∀ k ∈ K, ∀ n ∈ Icc n₀ n₁, ‖v k n t‖ ^ 2 ≤ Real.exp 1 * ‖left κ (unitOf κ δ k) c₀ c₁ (sight w δ) n 0 (Ψ 0)‖ ^ 2 := fun k hk n hn => by
    have := slow T0 ht (H := fun s => h s (n + unitOf κ δ k ^ 2 * s)) (fun s hs => wi.self s _ (by
      have : 0 ≤ unitOf κ δ k ^ 2 * s := mul_nonneg (sq_nonneg _) hs.1
      linarith [hn.1])) (unitOf κ δ k) (f := v k n) (R := fun _ => 0) continuous_const fun s hs => ((hv k hk n hn).2 s hs).congr_deriv (by rw [add_zero])
    simpa [(hv k hk n hn).1] using this
  have p1 := left_out_all δ0 m01 sw.c sw.zero (c₀ := c₀) (c₁ := c₁) (by linarith) (by linarith) (row so.whole t) K B
  have p2 := kept_all κ0 δ0 y0 m01 ht low high sw.c so.whole hK bc (v := fun k n => v k n t) vc (fun k hk n hn => near' k hk n hn (v k n) (hv k hk n hn).1 (hv k hk n hn).2) long sum sumb' B
  have q : (δ + x) * (A * N + Real.exp 1 * (A * N)) + C * N * (δ ^ 2 + x ^ 2) / (2 * (δ + x)) ≤ (A * (1 + Real.exp 1) + C / 2) * N * (δ + x) := by
    have s : C * N * (δ ^ 2 + x ^ 2) / (2 * (δ + x)) ≤ C / 2 * N * (δ + x) := by
      rw [div_le_iff₀ (by positivity)]
      have : δ ^ 2 + x ^ 2 ≤ (δ + x) * (δ + x) := by nlinarith [mul_pos δ0 x0]
      calc C * N * (δ ^ 2 + x ^ 2) ≤ C * N * ((δ + x) * (δ + x)) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    linarith
  have p3 := p2.trans (mul_le_mul_of_nonneg_left q (sq_nonneg _))
  have tri := abs_sub_le (∫ m in m₀..m₁, ∫ c in c₀..c₁, sight w δ (c - m) ^ 2 * ‖B (Ψ t c)‖ ^ 2) (∑ k ∈ K, 1 / (4 * δ) * ∫ m in m₀..m₁, ‖B (part δ c₀ c₁ k (sight w δ) m (Ψ t))‖ ^ 2) (∑ k ∈ K, 1 / (4 * δ) * ∫ m in m₀..m₁, ‖B (v k (m - unitOf κ δ k ^ 2 * t) t)‖ ^ 2)
  rw [mul_add]
  linarith

#print axioms part_clm
#print axioms left_out
#print axioms alike
#print axioms moved
#print axioms weigh_cont
#print axioms left_out_all
#print axioms same_length
#print axioms kept_all
#print axioms every_question
end Askedyes
