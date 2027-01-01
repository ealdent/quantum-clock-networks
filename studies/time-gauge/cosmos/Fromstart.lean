import Manystarts
import Mathlib.Analysis.Calculus.MeanValue

/- **The error along a history, from the start of the history alone.**

`Anytime.any_time` bounds the error by what the state says beside the history at all its moments. This cannot be added up over many starts, because it is not known at the start. Here the error is bounded by what the state says at the start.

**What is proved.** `beside s l` is what the packet at the moment `s` says if the distances to the middle of the packet in the directions `l`, each times `√K`, stand in front of it. Its change is a bounded combination of those with no more distances, and `1 / √K` times those with more (`Changes`, proved in `Allneighbours`).
1. If the change of a curve is at most `κ` times its size and `ε`, the curve is at most `(start + ε T) exp (κ T)` (`growth`, Gronwall's estimate).
2. A bound for the longer lists gives a better one for the shorter lists (`one_step`). After `n + 1` steps all of them are bounded at all moments by what the state says at the start, and a part that falls with any power of `1 / √K` (`all_moments`).
3. So the error against Schrödinger's equation is at most `C / √K` times what the state says at the start with at most `m` distances in front, and `C / √K ^ (n + 1)` times the weight of the state near the history. One `C` is enough for all histories of a family (`from_start`).

**What this does not show.** `C` grows like `exp (C' T)` with the length of the history, and no value is given. `m` is about `n (n + 2)`. -/
namespace Fromstart
open scoped InnerProductSpace
open Set Topology Function Manyheavy Movingwave Historywave Everyhistory Anylaw Anyhistory Anyevolution Anypart Manystarts

/-- **Growth.** What changes at most at the rate `κ` times its size plus `ε` is at most `(start + ε T) exp (κ T)`. -/
theorem growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T κ ε : ℝ} (κ0 : 0 ≤ κ) (ε0 : 0 ≤ ε) {u g : ℝ → E} (cu : ContinuousOn u (Icc 0 T)) (du : ∀ s ∈ Ioo 0 T, HasDerivAt u (g s) s) (hg : ∀ s ∈ Ioo 0 T, ‖g s‖ ≤ κ * ‖u s‖ + ε) :
    ∀ t ∈ Icc 0 T, ‖u t‖ ≤ (‖u 0‖ + ε * T) * Real.exp (κ * T) := by
  intro t ht
  have T0 : 0 ≤ T := ht.1.trans ht.2
  rcases ht.1.eq_or_lt with e | t0
  · rw [← e]
    exact (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))).trans (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg ε0 T0]) (Real.exp_pos _).le)
  have main : ∀ η > 0, ‖u t‖ ≤ (‖u 0‖ + η + (ε + η) * T) * Real.exp (κ * T) := fun η η0 => by
    have c0 : Filter.Tendsto (fun s => ‖u s‖) (𝓝[Ioo 0 t] 0) (𝓝 ‖u 0‖) := ((cu 0 ⟨le_rfl, T0⟩).mono fun s hs => ⟨hs.1.le, hs.2.le.trans ht.2⟩).norm
    have ne : (𝓝[Ioo 0 t] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo t0.ne]; exact ⟨le_rfl, t0.le⟩)
    obtain ⟨a, ha, a0⟩ := ((c0.eventually (gt_mem_nhds (by linarith : ‖u 0‖ < ‖u 0‖ + η))).and self_mem_nhdsWithin).exists
    have sub : Icc a t ⊆ Icc 0 T := fun s hs => ⟨a0.1.le.trans hs.1, hs.2.trans ht.2⟩
    have dB : ∀ s, HasDerivAt (fun s => (‖u 0‖ + η + (ε + η) * (s - a)) * Real.exp (κ * (s - a))) ((ε + η) * Real.exp (κ * (s - a)) + (‖u 0‖ + η + (ε + η) * (s - a)) * (Real.exp (κ * (s - a)) * κ)) s := fun s => by
      have d1 : HasDerivAt (fun s : ℝ => s - a) 1 s := (hasDerivAt_id s).sub_const a
      have one : HasDerivAt (fun s => ‖u 0‖ + η + (ε + η) * (s - a)) (ε + η) s := by simpa using (d1.const_mul (ε + η)).const_add (‖u 0‖ + η)
      have two : HasDerivAt (fun s => Real.exp (κ * (s - a))) (Real.exp (κ * (s - a)) * κ) s := by simpa using (d1.const_mul κ).exp
      exact one.mul two
    have := image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f := u) (f' := g) (cu.mono sub) (fun s hs => (du s ⟨a0.1.trans_le hs.1, hs.2.trans_le ht.2⟩).hasDerivWithinAt)
      (B := fun s => (‖u 0‖ + η + (ε + η) * (s - a)) * Real.exp (κ * (s - a))) (by simpa using ha.le) dB (fun s hs e => ?_) ⟨a0.2.le, le_rfl⟩
    · have l : t - a ≤ T := by linarith [a0.1, ht.2]
      have l0 : 0 ≤ t - a := by linarith [a0.2]
      have n0 := norm_nonneg (u 0)
      have e0 : 0 ≤ ε + η := by linarith
      exact this.trans (mul_le_mul (by nlinarith) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left l κ0)) (Real.exp_pos _).le (by positivity))
    · refine (hg s ⟨a0.1.trans_le hs.1, hs.2.trans_le ht.2⟩).trans_lt ?_
      rw [e]
      have one : 1 ≤ Real.exp (κ * (s - a)) := Real.one_le_exp (mul_nonneg κ0 (by linarith [hs.1]))
      nlinarith
  refine ge_of_tendsto (f := fun η => (‖u 0‖ + η + (ε + η) * T) * Real.exp (κ * T)) (x := 𝓝[>] 0) ?_ (Filter.eventually_of_mem self_mem_nhdsWithin main)
  have : ContinuousAt (fun η : ℝ => (‖u 0‖ + η + (ε + η) * T) * Real.exp (κ * T)) 0 := by fun_prop
  simpa using this.tendsto.mono_left nhdsWithin_le_nhds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The words with at most `m` letters. -/
abbrev Short (ι : Type*) (m : ℕ) := {l : List ι // l.length ≤ m}

omit [Fintype ι] [DecidableEq ι] in
/-- There are finitely many of them. -/
theorem short_finite [Finite ι] (m : ℕ) : Finite (Short ι m) := by
  refine Finite.of_surjective (fun x : Σ j : Fin (m + 1), Fin j → ι => (⟨List.ofFn x.2, by rw [List.length_ofFn]; omega⟩ : Short ι m)) fun l => ⟨⟨⟨l.1.length, by have := l.2; omega⟩, l.1.get⟩, Subtype.ext (List.ofFn_get l.1)⟩

noncomputable instance (m : ℕ) : Fintype (Short ι m) := @Fintype.ofFinite _ (short_finite m)

/-- **How the answers with distances in front change**, for a whole family of histories. This is the statement of `Allneighbours.neighbours_move`. -/
def Changes (L : Law ι W) (n : ℕ) (T R : ℝ) {P : Type*} (Z : Set P) (q p : P → ℝ → ι → ℝ) (M : P → ℝ → ι → ι → ℂ) (c : P → ℝ → ℂ) (A : P → ℝ → ℝ) : Prop :=
  ∀ m : ℕ, ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, Obeys L K (tube T R (q z)) Ψ → ∀ l : List ι, l.length ≤ m →
    ContinuousOn (fun s => beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l) (Icc 0 T) ∧ ∀ s ∈ Ioo 0 T,
    ∃ r : W, HasDerivAt (fun s => beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l) (-(Complex.I • L.energy (q z s) (beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l)) + r) s ∧
      ∀ B, 0 ≤ B → (∀ l' : List ι, l'.length ≤ m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) → ∀ B', 0 ≤ B' → (∀ l' : List ι, l'.length ≤ m + n + 2 → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B') →
        ‖r‖ ≤ (if l = [] then 0 else C * B) + C / √K * B' + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s

/-- **They are never larger than the weight of the state.** This is the statement of `Allneighbours.neighbours_le`. -/
def Crude (T R : ℝ) {P : Type*} (Z : Set P) (q p : P → ℝ → ι → ℝ) (M : P → ℝ → ι → ι → ℂ) (c : P → ℝ → ℂ) (A : P → ℝ → ℝ) (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] : Prop :=
  ∀ m : ℕ, ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l‖ ≤ C * weight K R (q z) (M z) (c z) Ψ s

section
variable {L : Law ι W} {n : ℕ} {T R : ℝ} {P : Type*} {Z : Set P} {q p : P → ℝ → ι → ℝ} {M : P → ℝ → ι → ι → ℂ} {c : P → ℝ → ℂ} {A : P → ℝ → ℝ}

/-- **One step**: a bound for the longer words at all moments gives a better one for the shorter words. -/
theorem one_step (ch : Changes L n T R Z q p M c A) (T0 : 0 ≤ T) {e : ℝ} (e0 : 0 ≤ e) (he : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ‖L.energy (q z s)‖ ≤ e) (m : ℕ) :
    ∃ E, 0 ≤ E ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, Obeys L K (tube T R (q z)) Ψ → ∀ w, (∀ s ∈ Icc 0 T, weight K R (q z) (M z) (c z) Ψ s ≤ w) →
      ∀ B₀, 0 ≤ B₀ → (∀ l : List ι, l.length ≤ m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ 0 l‖ ≤ B₀) → ∀ X, 0 ≤ X → (∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ m + n + 2 → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l‖ ≤ X) →
        ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l‖ ≤ E * (B₀ + X / √K + w / √K ^ (n + 1)) := by
  obtain ⟨C, C0, h⟩ := ch m
  refine ⟨(1 + C * T) * Real.exp ((e + C) * T), by positivity, fun K K1 Ψ cΨ z hz so w hw B₀ B₀0 start X X0 hX s hs l hl => ?_⟩
  have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
  have w0 : 0 ≤ w := (weight_nonneg K R (q z) (M z) (c z) Ψ 0).trans (hw 0 ⟨le_rfl, T0⟩)
  let u : ℝ → Short ι m → W := fun s l => beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l.1
  have cu : ContinuousOn u (Icc 0 T) := continuousOn_pi.mpr fun l => (h K K1 Ψ cΨ z hz so l.1 l.2).1
  have each : ∀ s ∈ Ioo 0 T, ∀ l : Short ι m, ∃ g : W, HasDerivAt (fun s => u s l) g s ∧ ‖g‖ ≤ (e + C) * ‖u s‖ + (C / √K * X + C / √K ^ (n + 1) * w) := fun s hs l => by
    have hs' := Ioo_subset_Icc_self hs
    obtain ⟨r, d, hr⟩ := (h K K1 Ψ cΨ z hz so l.1 l.2).2 s hs
    refine ⟨_, d, ?_⟩
    have b : ∀ l' : List ι, l'.length ≤ m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ ‖u s‖ := fun l' hl' => norm_le_pi_norm (u s) ⟨l', hl'⟩
    have r1 := hr ‖u s‖ (norm_nonneg _) b X X0 fun l' hl' => hX s hs' l' hl'
    have i : (if l.1 = [] then 0 else C * ‖u s‖) ≤ C * ‖u s‖ := by split_ifs; exacts [by positivity, le_rfl]
    have v : C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s ≤ C / √K ^ (n + 1) * w := mul_le_mul_of_nonneg_left (hw s hs') (by positivity)
    have f : ‖-(Complex.I • L.energy (q z s) (beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l.1))‖ ≤ e * ‖u s‖ := by
      rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (he z hz s hs') (b l.1 l.2) (norm_nonneg _) e0)
    exact (norm_add_le _ _).trans (by linarith)
  choose! g dg hg using each
  have main := growth (κ := e + C) (ε := C / √K * X + C / √K ^ (n + 1) * w) (by positivity) (by positivity) cu (fun s hs => hasFDerivAt_pi'.mpr fun l => dg s hs l) (fun s hs => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => hg s hs l) s hs
  have at0 : ‖u 0‖ ≤ B₀ := (pi_norm_le_iff_of_nonneg B₀0).mpr fun l => start l.1 l.2
  refine (norm_le_pi_norm (u s) ⟨l, hl⟩).trans (main.trans ?_)
  have x0 : 0 ≤ X / √K := by positivity
  have y0 : 0 ≤ w / √K ^ (n + 1) := by positivity
  calc _ ≤ (B₀ + (C / √K * X + C / √K ^ (n + 1) * w) * T) * Real.exp ((e + C) * T) := by gcongr
    _ = (B₀ + C * T * (X / √K + w / √K ^ (n + 1))) * Real.exp ((e + C) * T) := by ring
    _ ≤ ((1 + C * T) * (B₀ + X / √K + w / √K ^ (n + 1))) * Real.exp ((e + C) * T) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have : 0 ≤ C * T := by positivity
      nlinarith [mul_nonneg this B₀0]
    _ = _ := by ring

/-- **The neighbours at all moments, from the start.** -/
theorem all_moments (ch : Changes L n T R Z q p M c A) (cr : Crude T R Z q p M c A W) (T0 : 0 ≤ T) {e : ℝ} (e0 : 0 ≤ e) (he : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ‖L.energy (q z s)‖ ≤ e) (j : ℕ) (hj : j ≤ n + 1) : ∀ m : ℕ,
    ∃ m' E, 0 ≤ E ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, Obeys L K (tube T R (q z)) Ψ → ∀ w, (∀ s ∈ Icc 0 T, weight K R (q z) (M z) (c z) Ψ s ≤ w) →
      ∀ B₀, 0 ≤ B₀ → (∀ l : List ι, l.length ≤ m' → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ 0 l‖ ≤ B₀) →
        ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l‖ ≤ E * (B₀ + w / √K ^ j) := by
  induction j with
  | zero =>
    intro m
    obtain ⟨C, C0, h⟩ := cr m
    refine ⟨0, C, C0, fun K K1 Ψ cΨ z hz _ w hw B₀ B₀0 _ s hs l hl => (h K K1 Ψ cΨ z hz s hs l hl).trans (mul_le_mul_of_nonneg_left ?_ C0)⟩
    rw [pow_zero, div_one]
    linarith [hw s hs]
  | succ j ih =>
    intro m
    obtain ⟨m', E, E0, h⟩ := ih (by omega) (m + n + 2)
    obtain ⟨E', E'0, h'⟩ := one_step ch T0 e0 he m
    refine ⟨max m m', E' * (2 + E), by positivity, fun K K1 Ψ cΨ z hz so w hw B₀ B₀0 start s hs l hl => ?_⟩
    have r1 : 1 ≤ √K := Real.one_le_sqrt.mpr K1
    have r0 : 0 < √K := by linarith
    have w0 : 0 ≤ w := (weight_nonneg K R (q z) (M z) (c z) Ψ 0).trans (hw 0 ⟨le_rfl, T0⟩)
    have a := h' K K1 Ψ cΨ z hz so w hw B₀ B₀0 (fun l hl => start l (hl.trans (le_max_left _ _))) (E * (B₀ + w / √K ^ j)) (by positivity) (h K K1 Ψ cΨ z hz so w hw B₀ B₀0 fun l hl => start l (hl.trans (le_max_right _ _))) s hs l hl
    refine a.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ E'0
    have p1 : w / √K ^ (n + 1) ≤ w / √K ^ (j + 1) := div_le_div_of_nonneg_left w0 (by positivity) (pow_le_pow_right₀ r1 hj)
    have p2 : E * (B₀ + w / √K ^ j) / √K = E * (B₀ / √K) + E * (w / √K ^ (j + 1)) := by rw [pow_succ]; field_simp
    have p3 : E * (B₀ / √K) ≤ E * B₀ := mul_le_mul_of_nonneg_left (div_le_self B₀0 r1) E0
    have p4 : 0 ≤ w / √K ^ (j + 1) := by positivity
    rw [p2]
    nlinarith

/-- **The error along every history, from the start.** One number `C` for all histories of the family. The state has to be looked at only at the start: if what it says there with up to `m` distances in front is at most `B₀`, the content follows Schrödinger's equation up to `C / √K * B₀`, and a part that falls with any power of `1 / √K` for the rest of the state. -/
theorem from_start (ch : Changes L n T R Z q p M c A) (cr : Crude T R Z q p M c A W) (T0 : 0 ≤ T) {e : ℝ} (e0 : 0 ≤ e) (he : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ‖L.energy (q z s)‖ ≤ e) (self : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ x y, ⟪L.energy (q z s) x, y⟫_ℂ = ⟪x, L.energy (q z s) y⟫_ℂ) :
    ∃ m C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, Obeys L K (tube T R (q z)) Ψ → ∀ w, (∀ s ∈ Icc 0 T, weight K R (q z) (M z) (c z) Ψ s ≤ w) →
      ∀ B₀, 0 ≤ B₀ → (∀ l : List ι, l.length ≤ m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ 0 l‖ ≤ B₀) →
        ∀ φ : ℝ → W, ContinuousOn φ (Icc 0 T) → (∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • L.energy (q z s) (φ s))) s) → φ 0 = told K R (q z) (p z) (M z) (c z) (A z) Ψ 0 →
          ∀ t ∈ Icc 0 T, ‖told K R (q z) (p z) (M z) (c z) (A z) Ψ t - φ t‖ ≤ C / √K * B₀ + C / √K ^ (n + 1) * w := by
  obtain ⟨C, C0, h⟩ := ch 0
  obtain ⟨m, E, E0, hE⟩ := all_moments ch cr T0 e0 he n (by omega) (0 + n + 2)
  refine ⟨m, C * (E + 1) * T, by positivity, fun K K1 Ψ cΨ z hz so w hw B₀ B₀0 start φ cφ dφ at0 t ht => ?_⟩
  have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
  have w0 : 0 ≤ w := (weight_nonneg K R (q z) (M z) (c z) Ψ 0).trans (hw 0 ⟨le_rfl, T0⟩)
  have near := hE K K1 Ψ cΨ z hz so w hw B₀ B₀0 start
  have nil : (fun s => beside K R (q z) (p z) (M z) (c z) (A z) Ψ s []) = told K R (q z) (p z) (M z) (c z) (A z) Ψ := funext fun s => beside_nil _ _ _ _ _ _ _ _ _
  obtain ⟨cont, moves⟩ := h K K1 Ψ cΨ z hz so [] le_rfl
  rw [nil] at cont
  have X0 : 0 ≤ E * (B₀ + w / √K ^ n) := by positivity
  have moves' : ∀ s ∈ Ioo 0 T, ∃ r : W, HasDerivAt (told K R (q z) (p z) (M z) (c z) (A z) Ψ) (-(Complex.I • L.energy (q z s) (told K R (q z) (p z) (M z) (c z) (A z) Ψ s)) + r) s ∧ ‖r‖ ≤ C / √K * (E * (B₀ + w / √K ^ n)) + C / √K ^ (n + 1) * w := fun s hs => by
    obtain ⟨r, dr, hr⟩ := moves s hs
    have hs' := Ioo_subset_Icc_self hs
    have a := hr _ (norm_nonneg (beside K R (q z) (p z) (M z) (c z) (A z) Ψ s [])) (fun l' hl' => by rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl')]) _ X0 (near s hs')
    rw [nil, beside_nil] at dr
    refine ⟨r, dr, a.trans ?_⟩
    rw [if_pos rfl, zero_add]
    have := mul_le_mul_of_nonneg_left (hw s hs') (by positivity : 0 ≤ C / √K ^ (n + 1))
    linarith
  choose! r dr hr using moves'
  refine (close (H := fun s => L.energy (q z s)) (self z hz) cont cφ dr dφ at0 hr ht).trans ?_
  have e1 : C / √K * (E * (B₀ + w / √K ^ n)) + C / √K ^ (n + 1) * w = C * E * (B₀ / √K) + C * (E + 1) * (w / √K ^ (n + 1)) := by
    rw [pow_succ]
    field_simp
    ring
  have e2 : C * (E + 1) * T / √K * B₀ + C * (E + 1) * T / √K ^ (n + 1) * w = (C * (E + 1) * (B₀ / √K) + C * (E + 1) * (w / √K ^ (n + 1))) * T := by ring
  rw [e1, e2]
  have p0 : 0 ≤ B₀ / √K := by positivity
  have p1 : 0 ≤ w / √K ^ (n + 1) := by positivity
  refine mul_le_mul ?_ ht.2 ht.1 (by positivity)
  nlinarith [mul_nonneg C0 p0]

end

#print axioms growth
#print axioms short_finite
#print axioms one_step
#print axioms all_moments
#print axioms from_start
end Fromstart
