import Askedall

/- **In every state without time all answers about the sizes of space leave the content as Schrödinger's equation says.**

**What is proved** (`every_state`). `Ψ` is any solution of the equation without time. Take all answers with a unit of at most `Q`, and a range of places. Each answer has its own bound (`bill`) for the distance between the state that it leaves and the state that Schrödinger's equation gives in its black hole. The bounds of all answers, added up with the weight of the answers, are at most a number times `N`. Here `N` is the largest weight of the state at one size of the sphere, and the number is written out. It holds `1 / κ`, the slopes of the window, and the change of the energy inside of the window.

What this does not show. Answers with a unit above `Q` are left out. Most of them belong to black holes of the same family, but the bound grows quickly with `Q`. The answer with the momentum zero belongs to no black hole. -/
namespace Askedevery
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Everyinside Askedsizes Askedall Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The bound for the answer `k` at the place `n`.** It is `toll` with the largest unit `Q` in place of the unit of the answer. -/
noncomputable def bill (κ δ T M Q c₀ c₁ : ℝ) (h : ℝ → ℝ → W →L[ℂ] W) (g g₁ g₂ : ℝ → ℝ) (Ψ : ℝ → ℝ → W) (t : ℝ) (k : ℤ) (n : ℝ) : ℝ :=
  2 * (Q / κ) ^ 2 * ‖left κ (unitOf κ δ k) c₀ c₁ g₁ n t (Ψ t)‖ ^ 2 + 2 * Real.exp 1 * (2 * (Q / κ) ^ 2 * ‖left κ (unitOf κ δ k) c₀ c₁ g₁ n 0 (Ψ 0)‖ ^ 2 +
    T * ∫ s in (0 : ℝ)..t, 3 * ((Q ^ 2 / κ * M) ^ 2 * ‖left κ (unitOf κ δ k) c₀ c₁ g₁ n s (Ψ s)‖ ^ 2 + Q ^ 2 * ‖left κ (unitOf κ δ k) c₀ c₁ g n s (fun c => h s c (Ψ s c) - h s (n + unitOf κ δ k ^ 2 * s) (Ψ s c))‖ ^ 2 +
      (Q ^ 3 / κ) ^ 2 * ‖left κ (unitOf κ δ k) c₀ c₁ g₂ n s (Ψ s)‖ ^ 2))

/-- The three parts of the bound are continuous in the place and in the size of the sphere. -/
theorem plain_cont {κ q c₀ c₁ : ℝ} {g : ℝ → ℝ} (gc : Continuous g) {Ψ : ℝ → ℝ → W} (Ψc : Continuous fun p : ℝ × ℝ => Ψ p.1 p.2) : Continuous fun p : ℝ × ℝ => ‖left κ q c₀ c₁ g p.1 p.2 (Ψ p.2)‖ ^ 2 :=
  (left_both gc (F := fun p c => Ψ p.2 c) (Ψc.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2)))).norm.pow 2

theorem off_cont {κ q c₀ c₁ : ℝ} {h : ℝ → ℝ → W →L[ℂ] W} (hc : Continuous fun p : ℝ × ℝ => h p.1 p.2) {g : ℝ → ℝ} (gc : Continuous g) {Ψ : ℝ → ℝ → W} (Ψc : Continuous fun p : ℝ × ℝ => Ψ p.1 p.2) :
    Continuous fun p : ℝ × ℝ => ‖left κ q c₀ c₁ g p.1 p.2 (fun c => h p.2 c (Ψ p.2 c) - h p.2 (p.1 + q ^ 2 * p.2) (Ψ p.2 c))‖ ^ 2 := by
  have a : Continuous fun p : (ℝ × ℝ) × ℝ => Ψ p.1.2 p.2 := Ψc.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2))
  have b : Continuous fun p : (ℝ × ℝ) × ℝ => h p.1.2 p.2 := hc.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2))
  have c : Continuous fun p : (ℝ × ℝ) × ℝ => h p.1.2 (p.1.1 + q ^ 2 * p.1.2) := hc.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.1.1 + q ^ 2 * p.1.2))
  exact (left_both gc (F := fun p c => h p.2 c (Ψ p.2 c) - h p.2 (p.1 + q ^ 2 * p.2) (Ψ p.2 c)) ((b.clm_apply a).sub (c.clm_apply a))).norm.pow 2

theorem bill_cont {κ δ T M Q c₀ c₁ t : ℝ} {h : ℝ → ℝ → W →L[ℂ] W} (hc : Continuous fun p : ℝ × ℝ => h p.1 p.2) {g g₁ g₂ : ℝ → ℝ} (w : Window δ g g₁ g₂) {Ψ : ℝ → ℝ → W} (Ψc : Continuous fun p : ℝ × ℝ => Ψ p.1 p.2) (k : ℤ) :
    Continuous (bill κ δ T M Q c₀ c₁ h g g₁ g₂ Ψ t k) := by
  have a := plain_cont (κ := κ) (q := unitOf κ δ k) (c₀ := c₀) (c₁ := c₁) w.c₁ Ψc
  have b := plain_cont (κ := κ) (q := unitOf κ δ k) (c₀ := c₀) (c₁ := c₁) w.c₂ Ψc
  have o := off_cont (κ := κ) (q := unitOf κ δ k) (c₀ := c₀) (c₁ := c₁) hc w.c Ψc
  have i := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun n s => 3 * ((Q ^ 2 / κ * M) ^ 2 * ‖left κ (unitOf κ δ k) c₀ c₁ g₁ n s (Ψ s)‖ ^ 2 + Q ^ 2 * ‖left κ (unitOf κ δ k) c₀ c₁ g n s (fun c => h s c (Ψ s c) - h s (n + unitOf κ δ k ^ 2 * s) (Ψ s c))‖ ^ 2 + (Q ^ 3 / κ) ^ 2 * ‖left κ (unitOf κ δ k) c₀ c₁ g₂ n s (Ψ s)‖ ^ 2))
    (continuous_const.mul (((continuous_const.mul a).add (continuous_const.mul o)).add (continuous_const.mul b))) 0 t
  exact (continuous_const.mul (col (f := fun n s => ‖left κ (unitOf κ δ k) c₀ c₁ g₁ n s (Ψ s)‖ ^ 2) a t)).add (continuous_const.mul ((continuous_const.mul (col (f := fun n s => ‖left κ (unitOf κ δ k) c₀ c₁ g₁ n s (Ψ s)‖ ^ 2) a 0)).add (continuous_const.mul i)))

theorem toll_le {κ δ T M Q c₀ c₁ t n : ℝ} (κ0 : 0 < κ) (T0 : 0 ≤ T) (t0 : 0 ≤ t) (M0 : 0 ≤ M) {h : ℝ → ℝ → W →L[ℂ] W} (hc : Continuous fun p : ℝ × ℝ => h p.1 p.2) {g g₁ g₂ : ℝ → ℝ} (w : Window δ g g₁ g₂)
    {Ψ : ℝ → ℝ → W} (Ψc : Continuous fun p : ℝ × ℝ => Ψ p.1 p.2) {k : ℤ} (hQ : |unitOf κ δ k| ≤ Q) : toll κ (unitOf κ δ k) T M c₀ c₁ h g g₁ g₂ Ψ t n ≤ bill κ δ T M Q c₀ c₁ h g g₁ g₂ Ψ t k n := by
  have a := row (f := fun n s => ‖left κ (unitOf κ δ k) c₀ c₁ g₁ n s (Ψ s)‖ ^ 2) (plain_cont (κ := κ) (q := unitOf κ δ k) (c₀ := c₀) (c₁ := c₁) w.c₁ Ψc) n
  have b := row (f := fun n s => ‖left κ (unitOf κ δ k) c₀ c₁ g₂ n s (Ψ s)‖ ^ 2) (plain_cont (κ := κ) (q := unitOf κ δ k) (c₀ := c₀) (c₁ := c₁) w.c₂ Ψc) n
  have o := row (f := fun n s => ‖left κ (unitOf κ δ k) c₀ c₁ g n s (fun c => h s c (Ψ s c) - h s (n + unitOf κ δ k ^ 2 * s) (Ψ s c))‖ ^ 2) (off_cont (κ := κ) (q := unitOf κ δ k) (c₀ := c₀) (c₁ := c₁) hc w.c Ψc) n
  unfold toll bill
  set q := unitOf κ δ k
  have Q0 : 0 ≤ Q := (abs_nonneg q).trans hQ
  have q2 : q ^ 2 ≤ Q ^ 2 := sq_le_sq' (by linarith [neg_abs_le q]) ((le_abs_self q).trans hQ)
  have h1 : (q / κ) ^ 2 ≤ (Q / κ) ^ 2 := by
    rw [div_pow, div_pow]
    gcongr
  have h2 : (q ^ 2 / κ * M) ^ 2 ≤ (Q ^ 2 / κ * M) ^ 2 := by gcongr
  have h3 : (q ^ 3 / κ) ^ 2 ≤ (Q ^ 3 / κ) ^ 2 := by
    have e : ∀ x : ℝ, (x ^ 3 / κ) ^ 2 = (x ^ 2) ^ 3 / κ ^ 2 := fun x => by rw [div_pow]; ring
    rw [e, e]
    gcongr
  have p0 : 0 ≤ (Q / κ) ^ 2 := sq_nonneg _
  have i : ∫ s in (0 : ℝ)..t, 3 * ((q ^ 2 / κ * M) ^ 2 * ‖left κ q c₀ c₁ g₁ n s (Ψ s)‖ ^ 2 + q ^ 2 * ‖left κ q c₀ c₁ g n s (fun c => h s c (Ψ s c) - h s (n + q ^ 2 * s) (Ψ s c))‖ ^ 2 + (q ^ 3 / κ) ^ 2 * ‖left κ q c₀ c₁ g₂ n s (Ψ s)‖ ^ 2) ≤
      ∫ s in (0 : ℝ)..t, 3 * ((Q ^ 2 / κ * M) ^ 2 * ‖left κ q c₀ c₁ g₁ n s (Ψ s)‖ ^ 2 + Q ^ 2 * ‖left κ q c₀ c₁ g n s (fun c => h s c (Ψ s c) - h s (n + q ^ 2 * s) (Ψ s c))‖ ^ 2 + (Q ^ 3 / κ) ^ 2 * ‖left κ q c₀ c₁ g₂ n s (Ψ s)‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on t0 ((continuous_const.mul (((continuous_const.mul a).add (continuous_const.mul o)).add (continuous_const.mul b))).intervalIntegrable _ _) ((continuous_const.mul (((continuous_const.mul a).add (continuous_const.mul o)).add (continuous_const.mul b))).intervalIntegrable _ _) fun s _ => ?_
    gcongr
  have j1 : 2 * (q / κ) ^ 2 * ‖left κ q c₀ c₁ g₁ n t (Ψ t)‖ ^ 2 ≤ 2 * (Q / κ) ^ 2 * ‖left κ q c₀ c₁ g₁ n t (Ψ t)‖ ^ 2 := by gcongr
  have j2 : (q / κ) ^ 2 * ‖left κ q c₀ c₁ g₁ n 0 (Ψ 0)‖ ^ 2 ≤ 2 * (Q / κ) ^ 2 * ‖left κ q c₀ c₁ g₁ n 0 (Ψ 0)‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  exact add_le_add j1 (mul_le_mul_of_nonneg_left (add_le_add j2 (mul_le_mul_of_nonneg_left i T0)) (by positivity))

variable [CompleteSpace W]

/-- What all answers together see of the state through a window. -/
theorem seen {κ δ T c₀ c₁ n₀ n₁ Γ N Q s : ℝ} (κ0 : 0 < κ) (δ0 : 0 < δ) (c01 : c₀ ≤ c₁) (n01 : n₀ ≤ n₁) (low : c₀ + δ ≤ n₀) (high : n₁ + Q ^ 2 * T + δ ≤ c₁) {g : ℝ → ℝ} (gc : Continuous g) (z : ∀ u, δ ≤ |u| → g u = 0)
    (Γ0 : 0 ≤ Γ) (hΓ : ∀ a b, a ≤ b → ∫ u in a..b, g u ^ 2 ≤ Γ) {K : Finset ℤ} (hK : ∀ k ∈ K, k ≠ 0 ∧ |unitOf κ δ k| ≤ Q) (hs : s ∈ Icc 0 T) {f : ℝ → W} (fc : Continuous f) (hN : ∫ c in c₀..c₁, ‖f c‖ ^ 2 ≤ N)
    {L : ℝ} {F : ℝ → ℝ → W} (Fc : Continuous fun p : ℝ × ℝ => F p.1 p.2) (le : ∀ m ∈ Icc c₀ c₁, ∀ c ∈ Icc c₀ c₁, |c - m| < δ → ‖F m c‖ ≤ L * ‖f c‖) :
    ∑ k ∈ K, ∫ n in n₀..n₁, ‖left κ (unitOf κ δ k) c₀ c₁ g n s (F (n + unitOf κ δ k ^ 2 * s))‖ ^ 2 ≤ 4 * δ * (L ^ 2 * Γ * N) := by
  have T0 : 0 ≤ T := hs.1.trans hs.2
  have QT : 0 ≤ Q ^ 2 * T := by positivity
  have top : ∀ k ∈ K, n₁ + unitOf κ δ k ^ 2 * s ≤ n₁ + Q ^ 2 * T := fun k hk => by
    have q2 : unitOf κ δ k ^ 2 ≤ Q ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK k hk).2 2
    have := mul_le_mul q2 hs.2 hs.1 (sq_nonneg Q)
    linarith
  refine (over_places κ0 δ0 hs.1 n01 gc z low high Fc (fun k hk => (hK k hk).1) top (by linarith)).trans ?_
  exact mul_le_mul_of_nonneg_left (spread Γ0 c01 (by linarith) gc z hΓ Fc fc (fun m hm => le m ⟨by linarith [hm.1], by linarith [hm.2]⟩) hN) (by positivity)

/-- **In every state without time: ask only for the sizes of space, and the content is left as Schrödinger's equation says.** `Ψ` is any solution of the equation without time, and nothing is asked of its edges. One question is asked at the size `t` of the sphere: where is `c`, and what is its momentum, as sharp as the window `g` allows. The answers are `(n + q ^ 2 * t, κ / q)`, where `q = unitOf κ δ k` runs through all units of length up to `Q`. Each of them names one black hole. For each answer the content is left in a state that is, up to `bill`, the one that Schrödinger's equation gives in this black hole, if it starts with what the same answer leaves at the first size. The second line bounds the error of all answers together, weighted with their chances. -/
theorem every_state {κ δ T M L Q N Γ Γ₁ Γ₂ c₀ c₁ n₀ n₁ t : ℝ} (κ0 : 0 < κ) (δ0 : 0 < δ) (T0 : 0 < T) (M0 : 0 ≤ M) (L0 : 0 ≤ L) (c01 : c₀ ≤ c₁) (n01 : n₀ ≤ n₁) (low : c₀ + δ ≤ n₀) (high : n₁ + Q ^ 2 * T + δ ≤ c₁)
    {h : ℝ → ℝ → W →L[ℂ] W} (hc : Continuous fun p : ℝ × ℝ => h p.1 p.2) (self : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, adjoint (h s c) = h s c) (hM : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖h s c‖ ≤ M)
    (hL : ∀ s ∈ Icc 0 T, ∀ m ∈ Icc c₀ c₁, ∀ c ∈ Icc c₀ c₁, ‖h s c - h s m‖ ≤ L * |c - m|) {g g₁ g₂ : ℝ → ℝ} (w : Window δ g g₁ g₂)
    (hΓ : ∀ a b, a ≤ b → ∫ u in a..b, g u ^ 2 ≤ Γ) (hΓ₁ : ∀ a b, a ≤ b → ∫ u in a..b, g₁ u ^ 2 ≤ Γ₁) (hΓ₂ : ∀ a b, a ≤ b → ∫ u in a..b, g₂ u ^ 2 ≤ Γ₂)
    {Ψ G : ℝ → ℝ → W} (so : Timeless κ h T c₀ c₁ Ψ G) (hN : ∀ s ∈ Icc 0 T, ∫ c in c₀..c₁, ‖Ψ s c‖ ^ 2 ≤ N) (ht : t ∈ Icc 0 T) {K : Finset ℤ} (hK : ∀ k ∈ K, k ≠ 0 ∧ |unitOf κ δ k| ≤ Q) :
    (∀ k ∈ K, ∀ n ∈ Icc n₀ n₁, ∀ v : ℝ → W, v 0 = left κ (unitOf κ δ k) c₀ c₁ g n 0 (Ψ 0) →
      (∀ s ∈ Icc 0 T, HasDerivAt v (-(Complex.I • unitOf κ δ k • h s (n + unitOf κ δ k ^ 2 * s) (v s))) s) →
      ‖left κ (unitOf κ δ k) c₀ c₁ g n t (Ψ t) - v t‖ ^ 2 ≤ bill κ δ T M Q c₀ c₁ h g g₁ g₂ Ψ t k n) ∧
    1 / (4 * δ) * ∑ k ∈ K, ∫ n in n₀..n₁, bill κ δ T M Q c₀ c₁ h g g₁ g₂ Ψ t k n ≤
      N * (2 * (Q / κ) ^ 2 * Γ₁ + 2 * Real.exp 1 * (2 * (Q / κ) ^ 2 * Γ₁ + T * (T * (3 * ((Q ^ 2 / κ * M) ^ 2 * Γ₁ + Q ^ 2 * ((L * δ) ^ 2 * Γ) + (Q ^ 3 / κ) ^ 2 * Γ₂))))) := by
  have zI : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr T0.le
  have N0 : 0 ≤ N := (intervalIntegral.integral_nonneg c01 fun c _ => by positivity).trans (hN 0 zI)
  have pos : ∀ {g : ℝ → ℝ} {Γ : ℝ}, (∀ a b, a ≤ b → ∫ u in a..b, g u ^ 2 ≤ Γ) → 0 ≤ Γ := fun {g Γ} h => (intervalIntegral.integral_nonneg (zero_le_one (α := ℝ)) fun u _ => sq_nonneg (g u)).trans (h 0 1 zero_le_one)
  have place : ∀ k ∈ K, ∀ n ∈ Icc n₀ n₁, ∀ s ∈ Icc 0 T, c₀ + δ ≤ n + unitOf κ δ k ^ 2 * s ∧ n + unitOf κ δ k ^ 2 * s + δ ≤ c₁ := fun k hk n hn s hs => by
    have q2 : unitOf κ δ k ^ 2 ≤ Q ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK k hk).2 2
    have a := mul_le_mul q2 hs.2 hs.1 (sq_nonneg Q)
    have b : 0 ≤ unitOf κ δ k ^ 2 * s := mul_nonneg (sq_nonneg _) hs.1
    exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
  refine ⟨fun k hk n hn v start law => ?_, ?_⟩
  · have mem : ∀ s ∈ Icc 0 T, n + unitOf κ δ k ^ 2 * s ∈ Icc c₀ c₁ := fun s hs => ⟨by linarith [(place k hk n hn s hs).1], by linarith [(place k hk n hn s hs).2]⟩
    exact (one κ0 (unitOf_ne κ0 δ0 (hK k hk).1) T0 c01 hc (fun s hs => self s hs _ (mem s hs)) (fun s hs => hM s hs _ (mem s hs)) w so ht (fun s hs => (place k hk n hn s hs).1) (fun s hs => (place k hk n hn s hs).2) start law).trans
      (toll_le κ0 T0.le ht.1 M0 hc w so.whole (hK k hk).2)
  · have pΨ : ∀ s, Continuous fun p : ℝ × ℝ => Ψ s p.2 := fun s => (row so.whole s).comp continuous_snd
    have a₁ : ∀ s ∈ Icc 0 T, ∑ k ∈ K, ∫ n in n₀..n₁, ‖left κ (unitOf κ δ k) c₀ c₁ g₁ n s (Ψ s)‖ ^ 2 ≤ 4 * δ * (1 ^ 2 * Γ₁ * N) := fun s hs =>
      seen (F := fun _ => Ψ s) (T := T) κ0 δ0 c01 n01 low high w.c₁ w.zero₁ (pos hΓ₁) hΓ₁ hK hs (row so.whole s) (hN s hs) (pΨ s) fun m _ c _ _ => by rw [one_mul]
    have a₂ : ∀ s ∈ Icc 0 T, ∑ k ∈ K, ∫ n in n₀..n₁, ‖left κ (unitOf κ δ k) c₀ c₁ g₂ n s (Ψ s)‖ ^ 2 ≤ 4 * δ * (1 ^ 2 * Γ₂ * N) := fun s hs =>
      seen (F := fun _ => Ψ s) (T := T) κ0 δ0 c01 n01 low high w.c₂ w.zero₂ (pos hΓ₂) hΓ₂ hK hs (row so.whole s) (hN s hs) (pΨ s) fun m _ c _ _ => by rw [one_mul]
    have o : ∀ s ∈ Icc 0 T, ∑ k ∈ K, ∫ n in n₀..n₁, ‖left κ (unitOf κ δ k) c₀ c₁ g n s (fun c => h s c (Ψ s c) - h s (n + unitOf κ δ k ^ 2 * s) (Ψ s c))‖ ^ 2 ≤ 4 * δ * ((L * δ) ^ 2 * Γ * N) := fun s hs =>
      seen (F := fun m c => h s c (Ψ s c) - h s m (Ψ s c)) (T := T) κ0 δ0 c01 n01 low high w.c w.zero (pos hΓ) hΓ hK hs (row so.whole s) (hN s hs)
        ((((row hc s).comp continuous_snd).clm_apply (pΨ s)).sub (((row hc s).comp continuous_fst).clm_apply (pΨ s))) fun m hm c hc' near => by
          show ‖h s c (Ψ s c) - h s m (Ψ s c)‖ ≤ _
          rw [← ContinuousLinearMap.sub_apply]
          exact (h s c - h s m).le_of_opNorm_le ((hL s hs m hm c hc').trans (mul_le_mul_of_nonneg_left near.le L0)) _
    have g1 := pos hΓ₁
    have g2 := pos hΓ₂
    have g0 := pos hΓ
    have u := add_up K (T := T) (t := t) (n₀ := n₀) (n₁ := n₁) (p := 2 * (Q / κ) ^ 2) (u := (Q ^ 2 / κ * M) ^ 2) (v := Q ^ 2) (x := (Q ^ 3 / κ) ^ 2) (y := 2 * Real.exp 1)
      (A := fun k n s => ‖left κ (unitOf κ δ k) c₀ c₁ g₁ n s (Ψ s)‖ ^ 2) (O := fun k n s => ‖left κ (unitOf κ δ k) c₀ c₁ g n s (fun c => h s c (Ψ s c) - h s (n + unitOf κ δ k ^ 2 * s) (Ψ s c))‖ ^ 2)
      (B := fun k n s => ‖left κ (unitOf κ δ k) c₀ c₁ g₂ n s (Ψ s)‖ ^ 2) (fun k => plain_cont w.c₁ so.whole) (fun k => off_cont hc w.c so.whole) (fun k => plain_cont w.c₂ so.whole) ht
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) a₁ o a₂
    have d4 : 0 < 4 * δ := by positivity
    refine (mul_le_mul_of_nonneg_left u (one_div_pos.mpr d4).le).trans (le_of_eq ?_)
    field_simp

#print axioms plain_cont
#print axioms off_cont
#print axioms bill_cont
#print axioms toll_le
#print axioms seen
#print axioms every_state
end Askedevery
