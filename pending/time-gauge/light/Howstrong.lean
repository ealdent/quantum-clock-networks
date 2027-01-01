import Nearlykept
import Populated

/- **How strong the waves in the histories are.** `Truelight` says that every state `Φ` of light and matter that never changes is a mixture of finitely many histories, and in the history `j` the wave `k` has the amplitude `ρ j k`. Here the same histories are taken once more, and it is said how the amplitudes come from the state: their mean over the histories is the mean of the strength of the wave in `Φ`, and the mean of their squares is the mean number of quanta in `Φ`, counted up to `N k` and in units of `N k`. So a condition on the strength of the light can be stated about `Φ` itself. The proofs of `true_near` and `any_near` are those of `true_light` and `any_light` with these conclusions more. -/
namespace Howstrong
open scoped InnerProductSpace ComplexConjugate
open Overall OneTime Within Unfolds Matched Allwaves Inlight ContinuousLinearMap
open Histories hiding push
open Accord hiding only
open Stored Waveclocks Overtones Travels Anyroom MeasureTheory
open Atomlight Truecounts Strength Truelight Nearlykept Populated

variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

/-- **The light as the matter feels it.** One quantum is taken out of one of the waves of `S`, each time with the strength of the wave, and `g k` is done to the matter. All waves of `S` are added up, so their phases matter: two waves can cancel each other. This is the half of the interaction `glow` that takes quanta. The square of the length of `felt g N S Φ` says how strongly the light of the waves `S` acts on the matter in the state `Φ`. If the matter is a small antenna, this is the mean intensity of the light at its place. -/
noncomputable def felt (g : κ → W →L[ℂ] W) (N : κ → ℕ) (S : Finset κ) : Field κ W →L[ℂ] Field κ W := ∑ k ∈ S, beside (g k) * strong k (N k)

/-- `Truelight.true_light` with three conclusions more. The light acts as strongly in the histories as in the state, for every set `S` of the waves and all matter (`felt`). The mean of the amplitudes over the histories is the mean of the strength in the state, up to `z + L η`. The mean of their squares is the mean of the squared strength, up to twice as much. -/
theorem true_near [DecidableEq κ] {A : Type} [Fintype A] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (hU : Evolves (law f R) U fun _ => glow g N s) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ)
    {L : ℕ} (hL : L ≠ 0) {η T : ℝ} (hη : ∀ k ∈ s, √(1 / N k) ≤ η) (n0 : 0 ≤ η) (T0 : 0 ≤ T) (θ : A → (κ →₀ ℕ) → ℝ) (unity : ∀ n, ∑ a, θ a n ^ 2 = 1) {γ : ℝ} (c0 : 0 ≤ γ) (step : ∀ k ∈ s, ∀ n, ∑ a, (θ a (n + Finsupp.single k 1) - θ a n) ^ 2 ≤ γ ^ 2)
    {ρ : A → κ → ℝ} (ρ1 : ∀ a k, |ρ a k| ≤ 1) {σ : ℝ} (s0 : 0 ≤ σ) (win : ∀ a, ∀ k ∈ s, ∀ n, θ a n ≠ 0 → |root (N k) (n k) - ρ a k| ≤ σ)
    {G ν y z : ℝ} (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (hν : ν = T * (G * (2 * (L * η + γ)))) (hy : y = 2 / √L + γ + 2 * ν) (hz : z = σ + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J × A → Field κ W) (w : J → κ → ℂ), (∀ j k, ‖w j k‖ = 1) ∧ ∑ x, ‖χ x‖ ^ 2 = 1 ∧ (∀ k ∈ s, |∑ j, ρ j.2 k * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) Φ⟫_ℂ).re| ≤ z + L * η) ∧ (∀ k ∈ s, |∑ j, ρ j.2 k ^ 2 * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) (dim k (N k) Φ)⟫_ℂ).re| ≤ 2 * (z + L * η)) ∧ (∀ S ⊆ s, ∀ M : κ → W →L[ℂ] W, ∑ k ∈ S, ‖M k‖ ≤ G → |∑ x, ‖felt M N S (χ x)‖ ^ 2 - ‖felt M N S Φ‖ ^ 2| ≤ 2 * G * (G * γ + G * (L * η))) ∧ ∀ t, 0 ≤ t → t ≤ T →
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
  refine ⟨J, i, χ, w, w1, sum, fun k hk => ?_, fun k hk => ?_, fun S hSs M hM => ?_, fun t t0 tT => ?_⟩
  · exact mean_near sum (dim k (N k)) (ρ := fun x => ρ x.2 k) z0 (near k hk) (more.near hS hQ one _ _ (com k) (slow k hk))
  · have a := mean_twice sum (hS.capped k) (ρ := fun x => ρ x.2 k) (fun x => ρ1 x.2 k) z0 (near k hk) (more.near hS hQ one _ _ (com' k) fun Y hY => slow_twice (hS.capped k) (slow k hk Y hY))
    rw [← mul_add] at a
    exact a
  · refine more.felt hS hQ one n0 c0 (fun k x => dim_whole k (N k) x) hSs (m := fun k => beside (M k)) (fun k l => ?_) (fun k a => ?_) ((Finset.sum_le_sum fun k _ => beside_norm _).trans hM)
    · rw [hand_take]; exact (beside_put _ _).eq
    · exact (weigh_beside _).symm
  obtain ⟨a, c, d, e⟩ := all t t0 tT
  refine ⟨a, c, fun B => ?_, fun m hm => e (fun x => law f (m x)) fun x => ?_⟩
  · exact (d (beside B) (fun k _ => by rw [hand_take]; exact (beside_put _ _).eq) fun a => (weigh_beside B).symm).trans (mul_le_mul_of_nonneg_left (beside_norm B) (by positivity))
  · have := carry (f := f) (hm x) (fun t => drive_le g _ s (fun k => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, w1, mul_one]; exact ρ1 x.2 k) t) fun t => by rw [beside_star, (hm x).sym]
    simpa only [beside_drive] using this

/-- `Truelight.any_light` with the same three conclusions more. -/
theorem any_near [DecidableEq κ] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (hU : Evolves (law f R) U fun _ => glow g N s) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ)
    {L : ℕ} (hL : L ≠ 0) {m : ℕ} (hm : m ≠ 0) {η T : ℝ} (hη : ∀ k ∈ s, √(1 / N k) ≤ η) (n0 : 0 ≤ η) (T0 : 0 ≤ T)
    {G γ ν y z : ℝ} (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (hγ : γ = √(2 * m * η)) (hν : ν = T * (G * (2 * (L * η + γ)))) (hy : y = 2 / √L + γ + 2 * ν) (hz : z = 1 / m + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ), (∀ j k, ‖w j k‖ = 1) ∧ (∀ j k, 0 ≤ ρ j k ∧ ρ j k ≤ 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ (∀ k ∈ s, |∑ j, ρ j k * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) Φ⟫_ℂ).re| ≤ z + L * η) ∧ (∀ k ∈ s, |∑ j, ρ j k ^ 2 * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) (dim k (N k) Φ)⟫_ℂ).re| ≤ 2 * (z + L * η)) ∧ (∀ S ⊆ s, ∀ M : κ → W →L[ℂ] W, ∑ k ∈ S, ‖M k‖ ≤ G → |∑ x, ‖felt M N S (χ x)‖ ^ 2 - ‖felt M N S Φ‖ ^ 2| ≤ 2 * G * (G * γ + G * (L * η))) ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ k ∈ s, ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ k ∈ s, ∑ j, ‖dim k (N k) (U t (χ j)) - (ρ j k : ℂ) • U t (χ j)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : W →L[ℂ] W, ‖∑ j, ⟪U t (χ j), beside B (U t (χ j))⟫_ℂ - ⟪Φ, beside B Φ⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      ∀ μ : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (μ j) (drive g (fun k => -f k) s fun k => ρ j k * w j k)) → ∑ j, ‖U t (χ j) - law f (μ j) t (χ j)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have γ0 : 0 ≤ γ := by rw [hγ]; exact Real.sqrt_nonneg _
  have γ2 : γ ^ 2 = 2 * m * η := by rw [hγ, Real.sq_sqrt (by positivity)]
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := true_near (A := Fin s.card → Fin (m + 1)) g N s hU one rest hL hη n0 T0 (pane N s m) (pane_unity N s m) γ0 (fun k hk n => (pane_step N s m hk n).trans (by rw [γ2]; exact mul_le_mul_of_nonneg_left (hη k hk) (by positivity))) (ρ := level s m) (fun a k => abs_le.mpr ⟨by linarith [(level_bounds s m a k).1], (level_bounds s m a k).2⟩) (σ := 1 / m) (by positivity) (fun a k hk n h => pane_win N s m hm a hk n h) hG hν hy hz
  exact ⟨J × (Fin s.card → Fin (m + 1)), inferInstance, χ, fun x => w x.1, fun x => level s m x.2, fun x k => w1 x.1 k, fun x k => level_bounds s m x.2 k, sum, all⟩

/-- A mixture of histories in moving light up to a time and an error is one up to a shorter time and a larger error. -/
theorem weaker {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {g : κ → W →L[ℂ] W} {N : κ → ℕ} {s : Finset κ} {Φ : Field κ W} {T T' ε ε' : ℝ} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ} (h : Moving f R U g N s Φ T' ε' χ w ρ) (hT : T ≤ T') (e0 : 0 ≤ ε') (hε : ε' ≤ ε) : Moving f R U g N s Φ T ε χ w ρ where
  phases := h.phases
  strengths := h.strengths
  chances := h.chances
  goes t t0 tT k hk := (h.goes t t0 (tT.trans hT) k hk).trans (pow_le_pow_left₀ e0 hε 2)
  keeps t t0 tT k hk := (h.keeps t t0 (tT.trans hT) k hk).trans (pow_le_pow_left₀ e0 hε 2)
  shows t t0 tT B := (h.shows t t0 (tT.trans hT) B).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))
  obeys t t0 tT m hm := (h.obeys t t0 (tT.trans hT) m hm).trans (pow_le_pow_left₀ (mul_nonneg t0 e0) (mul_le_mul_of_nonneg_left hε t0) 2)

/-- **Every state that never changes is a mixture of histories in moving light, and the state says how strong the light is.** This is `Populated.moving` with three conclusions more about the same histories.

* The mean of the amplitudes `ρ j k` over the histories is the mean of the strength `dim k (N k)` of the wave `k` in the state `Φ`, up to `ε`. The strength is the root of the number of quanta in units of `√(N k)`, and numbers above `N k` count as `N k`.
* The mean of the squares `ρ j k ^ 2` is the mean of the squared strength in `Φ`, up to `ε`. This is the mean number of quanta in the wave `k`, counted up to `N k`, in units of `N k`.
* Take any set `S` of the waves and any matter `M` that acts on them with a strength of at most `G`. The light of these waves acts on it as strongly in the histories as in `Φ`, up to `ε`. This includes the phases between the waves (`felt`).

The number `N₀` depends only on the time `T`, the strength `G` of the interaction and the error `ε`. -/
theorem moving_strong [DecidableEq κ] {T G ε : ℝ} (T0 : 0 ≤ T) (G0 : 0 ≤ G) (e0 : 0 < ε) : ∃ N₀ : ℕ, ∀ (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ W),
    (Evolves (law f R) U fun _ => glow g N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → ∑ k ∈ s, ‖g k‖ ≤ G →
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ), Moving f R U g N s Φ T ε χ w ρ ∧
      (∀ k ∈ s, |∑ j, ρ j k * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) Φ⟫_ℂ).re| ≤ ε) ∧
      (∀ k ∈ s, |∑ j, ρ j k ^ 2 * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) (dim k (N k) Φ)⟫_ℂ).re| ≤ ε) ∧
      ∀ S ⊆ s, ∀ M : κ → W →L[ℂ] W, ∑ k ∈ S, ‖M k‖ ≤ G → |∑ j, ‖felt M N S (χ j)‖ ^ 2 - ‖felt M N S Φ‖ ^ 2| ≤ ε := by
  have G1 : 0 ≤ G + 1 := by linarith
  obtain ⟨e, e4, he, hG'⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ε / 4 ∧ (G + 1) * e = ε / 4 := ⟨ε / 4 / (G + 1), by positivity, div_le_self (by linarith) (by linarith), by field_simp⟩
  obtain ⟨L, m, N₀, hL, hm, h0, b1, b2, b3, b4⟩ := errors_small (T := T + 1) G1 e4
  refine ⟨N₀, fun f R U g N s Φ hU one rest big hG => ?_⟩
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
  obtain ⟨J, i, χ, w, ρ, w1, ρ1, sum, h1, h2, h3, all⟩ := any_near g N s hU one rest hL hm hη (Real.sqrt_nonneg _) (T := T + 1) (by linarith) (G := G + 1) (by linarith) rfl rfl rfl rfl
  have M : Moving f R U g N s Φ (T + 1) (e) χ w ρ := by
    refine ⟨w1, ρ1, sum, fun t t0 tT k hk => ?_, fun t t0 tT k hk => ?_, fun t t0 tT B => ?_, fun t t0 tT μ hμ => ?_⟩
    · exact ((all t t0 tT).1 k hk).trans (pow_le_pow_left₀ (by positivity) b1 2)
    · exact ((all t t0 tT).2.1 k hk).trans (pow_le_pow_left₀ (by positivity) b2 2)
    · exact ((all t t0 tT).2.2.1 B).trans (mul_le_mul_of_nonneg_right b3 (norm_nonneg _))
    · exact ((all t t0 tT).2.2.2 μ hμ).trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left b4 t0) 2)
  have k := mul_le_mul_of_nonneg_left both G1
  exact ⟨J, i, χ, w, ρ, weaker M (by linarith) e4.le (by linarith), fun k hk => (h1 k hk).trans (by linarith), fun k hk => (h2 k hk).trans (by linarith), fun S hS M' hM => (h3 S hS M' (hM.trans (by linarith))).trans (by linarith)⟩

#print axioms true_near
#print axioms any_near
#print axioms weaker
#print axioms moving_strong
end Howstrong
