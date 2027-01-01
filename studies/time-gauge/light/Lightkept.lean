import Glowkept
import Lawstands

/- **The light in the histories is as strong as in the state, at every time.** `Howstrong.moving_strong` divides a state of light and matter that never changes into histories with moving light. Here the same division has one property more (`moving_kept`): at every time, and not only at the beginning, the whole force of the light in the histories is as strong as in the state. The proofs of `true_kept`, `any_kept` and `moving_kept` are those of `Howstrong` with this conclusion more. -/
namespace Lightkept
open scoped InnerProductSpace ComplexConjugate
open Overall OneTime Within Unfolds Matched Allwaves Inlight ContinuousLinearMap
open Histories hiding push
open Accord hiding only
open Stored Waveclocks Overtones Travels Anyroom MeasureTheory
open Atomlight Truecounts Strength Truelight Nearlykept Populated Howstrong

variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

/-- The new conclusion, from `Glowkept.later`. -/
theorem glow_kept [DecidableEq κ] {A : Type} [Fintype A] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (hU : Evolves (law f R) U fun _ => glow g N s) {L : ℕ} {η T : ℝ} (hη : ∀ k ∈ s, √(1 / N k) ≤ η) (n0 : 0 ≤ η) {θ : A → (κ →₀ ℕ) → ℝ} {γ : ℝ} (c0 : 0 ≤ γ) (h1 : ∀ a n, |θ a n| ≤ 1) (unity : ∀ n, ∑ a, θ a n ^ 2 = 1) (step : ∀ k ∈ s, ∀ n, ∑ a, (θ a (n + Finsupp.single k 1) - θ a n) ^ 2 ≤ γ ^ 2) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ)
    {G ν : ℝ} (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (hν : ν = T * (G * (2 * (L * η + γ)))) {J : Type} [Fintype J] {χ : J × A → Field κ W} (sh : Shown (hand (W := W)) s L (fun a => shade (θ a) (h1 a)) Φ χ) {M : κ → W →L[ℂ] W} (hM : ∑ k ∈ s, ‖M k‖ ≤ G) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    |∑ x, ‖glow M N s (U t (χ x))‖ ^ 2 - ‖glow M N s Φ‖ ^ 2| ≤ 2 * (2 * G) * (2 * G * ν + (G * (2 * γ) + G * (2 * (L * η)))) := by
  obtain ⟨U₂, hU₂, -, -⟩ := Lawstands.true_law (f := f) (R := fun _ => LinearIsometryEquiv.refl ℂ W) (fun _ => continuous_const) M N s
  have a := (Finset.sum_le_sum fun k (_ : k ∈ s) => beside_norm (κ := κ) (g k)).trans hG
  have b := (Finset.sum_le_sum fun k (_ : k ∈ s) => beside_norm (κ := κ) (M k)).trans hM
  rw [glow_pull]
  refine Glowkept.later sh (true_strong g N s hη hU) (sorts_light g N s θ h1 unity step) (true_strong M N s hη hU₂) (sorts_light M N s θ h1 unity step) one rest c0 n0 (fun k x => dim_whole k (N k) x) b ?_ t0 tT
  rw [hν, zero_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a (by positivity)) (t0.trans tT)

/-- `Howstrong.true_near` with one conclusion more: at every time up to `T`, the interaction of any matter `M` with the light makes of the histories something of the same size as of the state. -/
theorem true_kept [DecidableEq κ] {A : Type} [Fintype A] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (hU : Evolves (law f R) U fun _ => glow g N s) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ)
    {L : ℕ} (hL : L ≠ 0) {η T : ℝ} (hη : ∀ k ∈ s, √(1 / N k) ≤ η) (n0 : 0 ≤ η) (T0 : 0 ≤ T) (θ : A → (κ →₀ ℕ) → ℝ) (unity : ∀ n, ∑ a, θ a n ^ 2 = 1) {γ : ℝ} (c0 : 0 ≤ γ) (step : ∀ k ∈ s, ∀ n, ∑ a, (θ a (n + Finsupp.single k 1) - θ a n) ^ 2 ≤ γ ^ 2)
    {ρ : A → κ → ℝ} (ρ1 : ∀ a k, |ρ a k| ≤ 1) {σ : ℝ} (s0 : 0 ≤ σ) (win : ∀ a, ∀ k ∈ s, ∀ n, θ a n ≠ 0 → |root (N k) (n k) - ρ a k| ≤ σ)
    {G ν y z : ℝ} (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (hν : ν = T * (G * (2 * (L * η + γ)))) (hy : y = 2 / √L + γ + 2 * ν) (hz : z = σ + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J × A → Field κ W) (w : J → κ → ℂ), (∀ j k, ‖w j k‖ = 1) ∧ ∑ x, ‖χ x‖ ^ 2 = 1 ∧ (∀ k ∈ s, |∑ j, ρ j.2 k * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) Φ⟫_ℂ).re| ≤ z + L * η) ∧ (∀ k ∈ s, |∑ j, ρ j.2 k ^ 2 * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) (dim k (N k) Φ)⟫_ℂ).re| ≤ 2 * (z + L * η)) ∧ (∀ S ⊆ s, ∀ M : κ → W →L[ℂ] W, ∑ k ∈ S, ‖M k‖ ≤ G → |∑ x, ‖felt M N S (χ x)‖ ^ 2 - ‖felt M N S Φ‖ ^ 2| ≤ 2 * G * (G * γ + G * (L * η))) ∧ (∀ t, 0 ≤ t → t ≤ T → ∀ M : κ → W →L[ℂ] W, ∑ k ∈ s, ‖M k‖ ≤ G → |∑ x, ‖glow M N s (U t (χ x))‖ ^ 2 - ‖glow M N s Φ‖ ^ 2| ≤ 2 * (2 * G) * (2 * G * ν + (G * (2 * γ) + G * (2 * (L * η))))) ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ k ∈ s, ∑ x, ‖hand k (U t (χ x)) - (w x.1 k * turn (-f k * t)) • U t (χ x)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ k ∈ s, ∑ x, ‖dim k (N k) (U t (χ x)) - (ρ x.2 k : ℂ) • U t (χ x)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : W →L[ℂ] W, ‖∑ x, ⟪U t (χ x), beside B (U t (χ x))⟫_ℂ - ⟪Φ, beside B Φ⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      ∀ m : J × A → ℝ → W ≃ₗᵢ[ℂ] W, (∀ x, Evolves R (m x) (drive g (fun k => -f k) s fun k => ρ x.2 k * w x.1 k)) → ∑ x, ‖U t (χ x) - law f (m x) t (χ x)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 := by
  have h1 : ∀ a n, |θ a n| ≤ 1 := fun a n => abs_le_of_unity (unity n) a
  have G0 : 0 ≤ G := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hG
  have ν0 : 0 ≤ ν := by rw [hν]; positivity
  have hS := true_strong (f := f) (R := R) g N s hη hU
  have hQ := sorts_light (f := f) (R := R) g N s θ h1 unity step
  obtain ⟨J, i, χ, w, w1, sum, more, all⟩ := hS.matter_near hQ c0 n0 one rest hL le_rfl T0 (fun k _ => (norm_eq_zero.mpr (sub_eq_zero.mpr (dim_whole k (N k) Φ))).le) ρ1 s0 (fun a k hk x => shade_window (θ a) (h1 a) k (N k) (win a k hk) x) ((Finset.sum_le_sum fun k _ => beside_norm _).trans hG) (hν.trans (by ring)) hy hz
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have near : ∀ k ∈ s, ∑ x, ‖dim k (N k) (χ x) - (ρ x.2 k : ℂ) • χ x‖ ^ 2 ≤ z ^ 2 := fun k hk => by
    have a := (all 0 le_rfl T0).2.1 k hk
    have e : ∀ x, ‖dim k (N k) (U 0 (χ x)) - (ρ x.2 k : ℂ) • U 0 (χ x)‖ = ‖dim k (N k) (χ x) - (ρ x.2 k : ℂ) • χ x‖ := fun x => by
      rw [hU.start, show dim k (N k) (law f R 0 (χ x)) = law f R 0 (dim k (N k) (χ x)) from weigh_law 0 (χ x), ← map_smul, ← map_sub, LinearIsometryEquiv.norm_map]
    simpa only [e] using a
  have slow : ∀ k ∈ s, ∀ Y, Word (fun i => adjoint (hand (W := W) i)) L s Y → ‖Y * dim k (N k) - dim k (N k) * Y‖ ≤ L * η := fun k hk Y hY =>
    word_slow (c := fun i => adjoint (hand (W := W) i)) (i := k) hS.short (hS.gentle k hk) (fun l lk => hS.foreign k l (Ne.symm lk)) (word_more hY)
  have com : ∀ k a, dim k (N k) * shade (W := W) (θ a) (h1 a) = shade (θ a) (h1 a) * dim k (N k) := fun k a => (hQ.strength a k).symm
  have com' : ∀ k a, dim k (N k) * dim k (N k) * shade (W := W) (θ a) (h1 a) = shade (θ a) (h1 a) * (dim k (N k) * dim k (N k)) := fun k a => by
    rw [mul_assoc, com k a, ← mul_assoc, com k a, mul_assoc]
  refine ⟨J, i, χ, w, w1, sum, fun k hk => ?_, fun k hk => ?_, fun S hSs M hM => ?_, fun t t0 tT M hM => ?_, fun t t0 tT => ?_⟩
  · exact mean_near sum (dim k (N k)) (ρ := fun x => ρ x.2 k) z0 (near k hk) (more.near hS hQ one _ _ (com k) (slow k hk))
  · have a := mean_twice sum (hS.capped k) (ρ := fun x => ρ x.2 k) (fun x => ρ1 x.2 k) z0 (near k hk) (more.near hS hQ one _ _ (com' k) fun Y hY => slow_twice (hS.capped k) (slow k hk Y hY))
    rw [← mul_add] at a
    exact a
  · refine more.felt hS hQ one n0 c0 (fun k x => dim_whole k (N k) x) hSs (m := fun k => beside (M k)) (fun k l => ?_) (fun k a => ?_) ((Finset.sum_le_sum fun k _ => beside_norm _).trans hM)
    · rw [hand_take]; exact (beside_put _ _).eq
    · exact (weigh_beside _).symm
  · exact glow_kept g N s hU hη n0 c0 h1 unity step one rest hG hν more hM t0 tT
  obtain ⟨a, c, d, e⟩ := all t t0 tT
  refine ⟨a, c, fun B => ?_, fun m hm => e (fun x => law f (m x)) fun x => ?_⟩
  · exact (d (beside B) (fun k _ => by rw [hand_take]; exact (beside_put _ _).eq) fun a => (weigh_beside B).symm).trans (mul_le_mul_of_nonneg_left (beside_norm B) (by positivity))
  · have := carry (f := f) (hm x) (fun t => drive_le g _ s (fun k => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, w1, mul_one]; exact ρ1 x.2 k) t) fun t => by rw [beside_star, (hm x).sym]
    simpa only [beside_drive] using this

/-- `Howstrong.any_near` with the same conclusion more. -/
theorem any_kept [DecidableEq κ] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (hU : Evolves (law f R) U fun _ => glow g N s) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ)
    {L : ℕ} (hL : L ≠ 0) {m : ℕ} (hm : m ≠ 0) {η T : ℝ} (hη : ∀ k ∈ s, √(1 / N k) ≤ η) (n0 : 0 ≤ η) (T0 : 0 ≤ T)
    {G γ ν y z : ℝ} (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (hγ : γ = √(2 * m * η)) (hν : ν = T * (G * (2 * (L * η + γ)))) (hy : y = 2 / √L + γ + 2 * ν) (hz : z = 1 / m + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ), (∀ j k, ‖w j k‖ = 1) ∧ (∀ j k, 0 ≤ ρ j k ∧ ρ j k ≤ 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ (∀ k ∈ s, |∑ j, ρ j k * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) Φ⟫_ℂ).re| ≤ z + L * η) ∧ (∀ k ∈ s, |∑ j, ρ j k ^ 2 * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) (dim k (N k) Φ)⟫_ℂ).re| ≤ 2 * (z + L * η)) ∧ (∀ S ⊆ s, ∀ M : κ → W →L[ℂ] W, ∑ k ∈ S, ‖M k‖ ≤ G → |∑ x, ‖felt M N S (χ x)‖ ^ 2 - ‖felt M N S Φ‖ ^ 2| ≤ 2 * G * (G * γ + G * (L * η))) ∧ (∀ t, 0 ≤ t → t ≤ T → ∀ M : κ → W →L[ℂ] W, ∑ k ∈ s, ‖M k‖ ≤ G → |∑ x, ‖glow M N s (U t (χ x))‖ ^ 2 - ‖glow M N s Φ‖ ^ 2| ≤ 2 * (2 * G) * (2 * G * ν + (G * (2 * γ) + G * (2 * (L * η))))) ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ k ∈ s, ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ k ∈ s, ∑ j, ‖dim k (N k) (U t (χ j)) - (ρ j k : ℂ) • U t (χ j)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : W →L[ℂ] W, ‖∑ j, ⟪U t (χ j), beside B (U t (χ j))⟫_ℂ - ⟪Φ, beside B Φ⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      ∀ μ : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (μ j) (drive g (fun k => -f k) s fun k => ρ j k * w j k)) → ∑ j, ‖U t (χ j) - law f (μ j) t (χ j)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have γ0 : 0 ≤ γ := by rw [hγ]; exact Real.sqrt_nonneg _
  have γ2 : γ ^ 2 = 2 * m * η := by rw [hγ, Real.sq_sqrt (by positivity)]
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := true_kept (A := Fin s.card → Fin (m + 1)) g N s hU one rest hL hη n0 T0 (pane N s m) (pane_unity N s m) γ0 (fun k hk n => (pane_step N s m hk n).trans (by rw [γ2]; exact mul_le_mul_of_nonneg_left (hη k hk) (by positivity))) (ρ := level s m) (fun a k => abs_le.mpr ⟨by linarith [(level_bounds s m a k).1], (level_bounds s m a k).2⟩) (σ := 1 / m) (by positivity) (fun a k hk n h => pane_win N s m hm a hk n h) hG hν hy hz
  exact ⟨J × (Fin s.card → Fin (m + 1)), inferInstance, χ, fun x => w x.1, fun x => level s m x.2, fun x k => w1 x.1 k, fun x k => level_bounds s m x.2 k, sum, all⟩

/-- One error that is small enough for all conclusions. -/
theorem share_error {G ε : ℝ} (G0 : 0 ≤ G) (e0 : 0 < ε) : ∃ e : ℝ, 0 < e ∧ e ≤ ε / 4 ∧ (G + 1) * e ≤ ε / 4 ∧ 8 * (G + 1) ^ 2 * e ≤ ε := by
  have g1 : 1 ≤ G + 1 := by linarith
  have g2 : G + 1 ≤ (G + 1) ^ 2 := by nlinarith
  have p : 0 < 8 * (G + 1) ^ 2 := by positivity
  have k : 8 * (G + 1) ^ 2 * (ε / (8 * (G + 1) ^ 2)) = ε := by field_simp
  have e1 : 0 < ε / (8 * (G + 1) ^ 2) := div_pos e0 p
  refine ⟨_, e1, ?_, ?_, k.le⟩
  · nlinarith [mul_le_mul_of_nonneg_right (g1.trans g2) e1.le]
  · nlinarith [mul_le_mul_of_nonneg_right g2 e1.le]

/-- The error of the new conclusion. -/
theorem last_error {g e ε ν x y : ℝ} (g0 : 0 ≤ g) (small : 8 * g ^ 2 * e ≤ ε) (both : g * (2 * (x + y)) ≤ e) (hν : 2 * ν ≤ e) (g1 : 1 ≤ g) (e1 : 0 ≤ e) : 2 * (2 * g) * (2 * g * ν + (g * (2 * y) + g * (2 * x))) ≤ ε := by
  have a := mul_le_mul_of_nonneg_left hν (sq_nonneg g)
  have b := mul_le_mul_of_nonneg_left both g0
  have c : g * e ≤ g ^ 2 * e := mul_le_mul_of_nonneg_right (by nlinarith) e1
  nlinarith

/-- **Every state that never changes is a mixture of histories in moving light, and at every time the light in them is as strong as in the state.** This is `Howstrong.moving_strong` with one conclusion more. Take any matter `M` that acts on the waves with a strength of at most `G`. At every time up to `T`, its interaction with the light makes of the histories something of the same size as of the state `Φ`, up to `ε`. The number `N₀` depends only on `T`, `G` and `ε`. It does not depend on the waves. -/
theorem moving_kept {T G ε : ℝ} (T0 : 0 ≤ T) (G0 : 0 ≤ G) (e0 : 0 < ε) : ∃ N₀ : ℕ, ∀ {κ : Type*} [Countable κ] [DecidableEq κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ W),
    (Evolves (law f R) U fun _ => glow g N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → ∑ k ∈ s, ‖g k‖ ≤ G →
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ), Moving f R U g N s Φ T ε χ w ρ ∧
      (∀ k ∈ s, |∑ j, ρ j k * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) Φ⟫_ℂ).re| ≤ ε) ∧
      (∀ k ∈ s, |∑ j, ρ j k ^ 2 * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) (dim k (N k) Φ)⟫_ℂ).re| ≤ ε) ∧
      (∀ S ⊆ s, ∀ M : κ → W →L[ℂ] W, ∑ k ∈ S, ‖M k‖ ≤ G → |∑ j, ‖felt M N S (χ j)‖ ^ 2 - ‖felt M N S Φ‖ ^ 2| ≤ ε) ∧
      ∀ t, 0 ≤ t → t ≤ T → ∀ M : κ → W →L[ℂ] W, ∑ k ∈ s, ‖M k‖ ≤ G → |∑ j, ‖glow M N s (U t (χ j))‖ ^ 2 - ‖glow M N s Φ‖ ^ 2| ≤ ε := by
  have G1 : 0 ≤ G + 1 := by linarith
  obtain ⟨e, e4, he, hG', hG2⟩ := share_error G0 e0
  obtain ⟨L, m, N₀, hL, hm, h0, b1, b2, b3, b4⟩ := errors_small (T := T + 1) G1 e4
  refine ⟨N₀, fun {κ _ _ W _ _ _} f R U g N s Φ hU one rest big hG => ?_⟩
  have p0 : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hη : ∀ k ∈ s, √(1 / (N k : ℝ)) ≤ √(1 / (N₀ : ℝ)) := fun k hk =>
    Real.sqrt_le_sqrt (one_div_le_one_div_of_le p0 (by exact_mod_cast big k hk))
  have both : (G + 1) * (2 * ((L : ℝ) * √(1 / (N₀ : ℝ)) + √(2 * m * √(1 / (N₀ : ℝ))))) ≤ e := by
    have x0 : 0 ≤ (L : ℝ) * √(1 / (N₀ : ℝ)) := by positivity
    have y0 : 0 ≤ √(2 * m * √(1 / (N₀ : ℝ))) := Real.sqrt_nonneg _
    generalize (L : ℝ) * √(1 / (N₀ : ℝ)) = x at *
    generalize √(2 * m * √(1 / (N₀ : ℝ))) = y at *
    have c : (G + 1) * (2 * (x + y)) ≤ (T + 1) * ((G + 1) * (2 * (x + y))) := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  have small : (L : ℝ) * √(1 / (N₀ : ℝ)) ≤ e := by
    have x0 : 0 ≤ (L : ℝ) * √(1 / (N₀ : ℝ)) := by positivity
    have y0 : 0 ≤ √(2 * m * √(1 / (N₀ : ℝ))) := Real.sqrt_nonneg _
    generalize (L : ℝ) * √(1 / (N₀ : ℝ)) = x at *
    generalize √(2 * m * √(1 / (N₀ : ℝ))) = y at *
    have a : 2 * (x + y) ≤ (G + 1) * (2 * (x + y)) := le_mul_of_one_le_left (by positivity) (by linarith)
    have c : (G + 1) * (2 * (x + y)) ≤ (T + 1) * ((G + 1) * (2 * (x + y))) := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  obtain ⟨J, i, χ, w, ρ, w1, ρ1, sum, h1, h2, h3, h4, all⟩ := any_kept g N s hU one rest hL hm hη (Real.sqrt_nonneg _) (T := T + 1) (by linarith) (G := G + 1) (by linarith) rfl rfl rfl rfl
  have M : Moving f R U g N s Φ (T + 1) (e) χ w ρ := by
    refine ⟨w1, ρ1, sum, fun t t0 tT k hk => ?_, fun t t0 tT k hk => ?_, fun t t0 tT B => ?_, fun t t0 tT μ hμ => ?_⟩
    · exact ((all t t0 tT).1 k hk).trans (pow_le_pow_left₀ (by positivity) b1 2)
    · exact ((all t t0 tT).2.1 k hk).trans (pow_le_pow_left₀ (by positivity) b2 2)
    · exact ((all t t0 tT).2.2.1 B).trans (mul_le_mul_of_nonneg_right b3 (norm_nonneg _))
    · exact ((all t t0 tT).2.2.2 μ hμ).trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left b4 t0) 2)
  have k := mul_le_mul_of_nonneg_left both G1
  exact ⟨J, i, χ, w, ρ, Howstrong.weaker M (by linarith) e4.le (by linarith), fun k hk => (h1 k hk).trans (by linarith), fun k hk => (h2 k hk).trans (by linarith), fun S hS M' hM => (h3 S hS M' (hM.trans (by linarith))).trans (by linarith), fun t t0 tT M' hM => (h4 t t0 (by linarith) M' (hM.trans (by linarith))).trans (last_error G1 hG2 both b3 (by linarith) e4.le)⟩

#print axioms glow_kept
#print axioms true_kept
#print axioms any_kept
#print axioms share_error
#print axioms last_error
#print axioms moving_kept
end Lightkept
