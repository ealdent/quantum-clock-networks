import Nostate

/- **A body with infinitely many levels changes in the histories.** This is `Eachbody.body_moves` and `Eachbody.body_moves_in` for a body whose levels need not be finite in number and whose energy need not be bounded. Take histories with one classical wave each (`Eachbody.Waves`) in which the body has a state of its own within the finite set `F` of levels. If light of one frequency leaves no state within `F` alone (`Leastlevels.Wakes`), the body changes at least as much as this light is strong (`level_moves`), and so in every selection of the histories (`level_moves_in`). In the selection the body needs a state within `F` only in the selected histories. So the histories in which the body is outside the levels `F` can be left out. -/
namespace Levelmoves
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn)
open Inlight (Evolves drive)
open Waveclocks (Field law beside hand)
open Truecounts (dim)
open Friedmann (step step_at)
open Standstill Restless Onlyeven Samepitch Pushed Anylight Bodylaw Eachbody Manylevels Leastlevels Nearlevels

variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {ι : Type*} {u : ι → Q} {e : ι → ℝ}
variable {f : κ → ℝ} {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)} {g : κ → W →L[ℂ] W} {a : κ → Q →L[ℂ] Q} {N : κ → ℕ} {s : Finset κ} {T ε γ : ℝ} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ} {q : J → Q}

/-- **If hardly anything about the body changes, the light and the energy do hardly anything to the steps between the levels `F'`** in the states of the body. -/
theorem own_steps (hu : Orthonormal ℂ u) (hE : Inside E) (free : Free E P R) (turns : Turns u e P) (feels : Feels E a g s) (cont : ∀ v, Continuous fun t => R t v) (start : ∀ x, U 0 x = x) (wav : Waves f R U g N s T ε χ w ρ) (has : Has E χ q) (T0 : 0 < T) (e0 : 0 ≤ ε) (sp : Spaced f s γ) {i : κ} (hi : i ∈ s) {G : ℝ} (G0 : 0 ≤ G) (aG : ∑ k ∈ s, ‖a k‖ ≤ G) {F' : Finset ι} {δ₁ : ℝ}
    (slk : ∀ (B C : W →L[ℂ] W) (v : ℝ), ‖B‖ ≤ 1 → ‖C‖ ≤ 2 * ‖energy u e F'‖ → 0 ≤ v → v ≤ f i → slack g s B C T ε γ v < δ₁) {y : ℝ} (calm : Calm U E χ T y) {n m : ι} (hn : n ∈ F') (hm : m ∈ F') :
    ∑ j, ‖χ j‖ ^ 2 * ‖⟪q j, acts (force a s f (f i) fun k => ρ j k * w j k) (hop u n m) (q j)⟫_ℂ‖ ≤ y * (f i + 2 * ‖energy u e F'‖ + 4 * G) + δ₁ ∧
    ∑ j, ‖χ j‖ ^ 2 * ‖⟪q j, acts (energy u e F') (hop u n m) (q j)⟫_ℂ‖ ≤ y * (f i + 2 * ‖energy u e F'‖ + 4 * G) + δ₁ := by
  have fi : 0 < f i := sp.pos.trans_le (sp.high i hi)
  have h0 := norm_nonneg (energy u e F')
  have y0 := calm_pos calm T0.le
  have b1 := hop_small hu n m
  have sizeC : ‖Complex.I • acts (energy u e F') (hop u n m)‖ ≤ 2 * ‖energy u e F'‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine (acts_norm _ _).trans ?_
    linarith [mul_le_mul_of_nonneg_left b1 h0]
  have rate := rate_inside hE free (hop_rate hu turns hn hm)
  have few : ∀ v, 0 ≤ v → v ≤ f i → ∀ t, 0 ≤ t → t ≤ T → stirred U g s χ (E (hop u n m)) (E (Complex.I • acts (energy u e F') (hop u n m))) v t ≤ y * (f i + 2 * ‖energy u e F'‖ + 4 * G) := fun v v0 vf t t0 tT => by
    refine (Eachbody.calm_rates hE feels calm _ _ v0 t0 tT).trans (mul_le_mul_of_nonneg_left ?_ y0)
    have h1 := load_le G0 aG b1 sizeC
    have h2 := mul_le_of_le_one_right v0 b1
    linarith
  have s1 := slk (E (hop u n m)) (E (Complex.I • acts (energy u e F') (hop u n m))) (f i) ((hE.small _).trans b1) ((hE.small _).trans sizeC) fi.le le_rfl
  have s2 := slk (E (hop u n m)) (E (Complex.I • acts (energy u e F') (hop u n m))) 0 ((hE.small _).trans b1) ((hE.small _).trans sizeC) le_rfl fi.le
  have l1 := body_light hE feels wav has cont start T0 e0 rate sp hi (few (f i) fi.le le_rfl)
  have l2 := body_alone hE wav has cont start T0 e0 rate sp (few 0 le_rfl fi.le)
  refine ⟨by linarith, ?_⟩
  have same : ∀ j, ‖χ j‖ ^ 2 * ‖⟪q j, (Complex.I • acts (energy u e F') (hop u n m)) (q j)⟫_ℂ‖ = ‖χ j‖ ^ 2 * ‖⟪q j, acts (energy u e F') (hop u n m) (q j)⟫_ℂ‖ := fun j => by
    rw [ContinuousLinearMap.smul_apply, inner_smul_right, norm_mul, Complex.norm_I, one_mul]
  simp only [same] at l2
  linarith

omit [Countable κ] [InnerProductSpace ℂ W] [CompleteSpace W] in
/-- **From the steps to the force**, with a state of the body in each history. If the operators `A j` and the energy do at most `Y` to each step between the levels `F'` in the states `q j`, weighted with the chances of the histories, then the weighted sizes of the `A j` are small. -/
theorem weighed_own (hu : Orthonormal ℂ u) {F F' : Finset ι} (sub : F ⊆ F') {c₁ : ℝ} {A : J → Q →L[ℂ] Q} (q1 : ∀ j, ‖q j‖ = 1) (qF : ∀ j, within u F (q j) = q j) (fl : ∀ j, c₁ * ‖A j‖ ≤ strike u F' (energy u e F) (A j) (q j)) {Y : ℝ}
    (H1 : ∀ n ∈ F', ∀ m ∈ F', ∑ j, ‖χ j‖ ^ 2 * ‖⟪q j, acts (A j) (hop u n m) (q j)⟫_ℂ‖ ≤ Y) (H2 : ∀ n ∈ F', ∀ m ∈ F', ∑ j, ‖χ j‖ ^ 2 * ‖⟪q j, acts (energy u e F') (hop u n m) (q j)⟫_ℂ‖ ≤ Y) :
    c₁ * ∑ j, ‖χ j‖ ^ 2 * ‖A j‖ ≤ (F'.card : ℝ) ^ 2 * (3 * Y) := by
  have each : ∀ j, c₁ * ‖A j‖ ≤ ∑ n ∈ F', ∑ m ∈ F', (‖⟪q j, acts (energy u e F') (hop u n m) (q j)⟫_ℂ‖ + 2 * ‖⟪q j, acts (A j) (hop u n m) (q j)⟫_ℂ‖) := fun j =>
    (fl j).trans ((strike_same hu sub (qF j) e (A j)).le.trans (strike_le hu (within_more hu sub (qF j)) (q1 j) e (A j)))
  have sumj : c₁ * ∑ j, ‖χ j‖ ^ 2 * ‖A j‖ ≤ ∑ j, ‖χ j‖ ^ 2 * ∑ n ∈ F', ∑ m ∈ F', (‖⟪q j, acts (energy u e F') (hop u n m) (q j)⟫_ℂ‖ + 2 * ‖⟪q j, acts (A j) (hop u n m) (q j)⟫_ℂ‖) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (each j) (sq_nonneg ‖χ j‖)
    linarith
  have swap : ∑ j, ‖χ j‖ ^ 2 * ∑ n ∈ F', ∑ m ∈ F', (‖⟪q j, acts (energy u e F') (hop u n m) (q j)⟫_ℂ‖ + 2 * ‖⟪q j, acts (A j) (hop u n m) (q j)⟫_ℂ‖) = ∑ n ∈ F', ∑ m ∈ F', ∑ j, ‖χ j‖ ^ 2 * (‖⟪q j, acts (energy u e F') (hop u n m) (q j)⟫_ℂ‖ + 2 * ‖⟪q j, acts (A j) (hop u n m) (q j)⟫_ℂ‖) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun n _ => Finset.sum_comm)
  have inner : ∀ n ∈ F', ∀ m ∈ F', ∑ j, ‖χ j‖ ^ 2 * (‖⟪q j, acts (energy u e F') (hop u n m) (q j)⟫_ℂ‖ + 2 * ‖⟪q j, acts (A j) (hop u n m) (q j)⟫_ℂ‖) ≤ 3 * Y := fun n hn m hm => by
    have e : ∑ j, ‖χ j‖ ^ 2 * (‖⟪q j, acts (energy u e F') (hop u n m) (q j)⟫_ℂ‖ + 2 * ‖⟪q j, acts (A j) (hop u n m) (q j)⟫_ℂ‖) = ∑ j, ‖χ j‖ ^ 2 * ‖⟪q j, acts (energy u e F') (hop u n m) (q j)⟫_ℂ‖ + 2 * ∑ j, ‖χ j‖ ^ 2 * ‖⟪q j, acts (A j) (hop u n m) (q j)⟫_ℂ‖ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    linarith [H1 n hn m hm, H2 n hn m hm]
  refine sumj.trans (swap.le.trans ((Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => inner n hn m hm).trans (le_of_eq ?_)))
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- **A body with infinitely many levels changes as much as the light is strong.** The levels `u n` are orthonormal and total, with any energies `e n`. `F` is a finite set of levels in which light with the frequency of the wave `i` leaves no state alone, unless it has no force on the body (`Leastlevels.Wakes`). Then there is a number `c > 0` with the following property. For every error `δ` there are a time `T` and an error `ε`. Take any histories with one classical wave each (`Waves`, up to `T` and `ε`) in which the body has a state of its own within the levels `F`. If every quantity of the body with a size of at most one changes in them by at most `y`, added up over them, then `y` is at least `c` times the mean strength with which the light of this frequency acts on the body (`might`), up to `δ`. -/
theorem level_moves (sp : Spaced f s γ) (hu : Orthonormal ℂ u) (total : ∀ x : Q, (∀ n, ⟪u n, x⟫_ℂ = 0) → x = 0) (e : ι → ℝ) (a : κ → Q →L[ℂ] Q) {i : κ} (hi : i ∈ s) {F : Finset ι} (wakes : Wakes u e a s f (f i) F) {G : ℝ} (G0 : 0 ≤ G) (aG : ∑ k ∈ s, ‖a k‖ ≤ G) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ ∀ (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (N : κ → ℕ) (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → Q),
      Inside E → Free E P R → Turns u e P → Feels E a g s → ∑ k ∈ s, ‖g k‖ ≤ G → (∀ v, Continuous fun t => R t v) → (∀ x, U 0 x = x) → Waves f R U g N s T ε χ w ρ → Has E χ q → (∀ j, within u F (q j) = q j) → ∀ y, Calm U E χ T y →
      c * ∑ j, might a s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 ≤ y + δ := by
  obtain ⟨F', sub, c₁, c0, fl⟩ := floor hu total wakes
  have fi : 0 < f i := sp.pos.trans_le (sp.high i hi)
  obtain ⟨L, hL⟩ : ∃ L, L = f i + 2 * ‖energy u e F'‖ + 4 * G := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  have D0 : 0 < 3 * (F'.card : ℝ) ^ 2 * L + 1 := by positivity
  refine ⟨c₁ / (3 * (F'.card : ℝ) ^ 2 * L + 1), div_pos c0 D0, fun δ δ0 => ?_⟩
  obtain ⟨T, ε, T0, ε0, -, small⟩ := no_slack (κ := κ) (W := W) G0 zero_le_one (by positivity : 0 ≤ 2 * ‖energy u e F'‖) fi.le sp.pos (mul_pos L0 δ0)
  refine ⟨T, ε, T0, ε0, fun E P R U g N J _ χ w ρ q hE free turns feels hG cont start wav has qF y calm => ?_⟩
  have y0 := calm_pos calm T0.le
  have st : ∀ n ∈ F', ∀ m ∈ F', ∑ j, ‖χ j‖ ^ 2 * ‖⟪q j, acts (force a s f (f i) fun k => ρ j k * w j k) (hop u n m) (q j)⟫_ℂ‖ ≤ y * L + L * δ ∧ ∑ j, ‖χ j‖ ^ 2 * ‖⟪q j, acts (energy u e F') (hop u n m) (q j)⟫_ℂ‖ ≤ y * L + L * δ := fun n hn m hm => by
    have h := own_steps hu hE free turns feels cont start wav has T0 ε0.le sp hi G0 aG (fun B C v hB hC v0 vf => small g s B C v hG hB hC v0 vf) calm hn hm
    rw [← hL] at h
    exact h
  have wd := weighed_own (e := e) (χ := χ) hu sub (A := fun j => force a s f (f i) fun k => (ρ j k : ℂ) * w j k) has.unit qF (fun j => fl (q j) (has.unit j) (qF j) (fun k => (ρ j k : ℂ) * w j k) (wav.force_le j)) (fun n hn m hm => (st n hn m hm).1) (fun n hn m hm => (st n hn m hm).2)
  have e1 : ∑ j, might a s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 = ∑ j, ‖χ j‖ ^ 2 * ‖force a s f (f i) fun k => (ρ j k : ℂ) * w j k‖ := Finset.sum_congr rfl fun j _ => by rw [might, mul_comm]
  rw [e1, div_mul_eq_mul_div, div_le_iff₀ D0]
  have yd : 0 ≤ y + δ := by positivity
  nlinarith

/-- **The body changes in every selection of the histories in which it has a state within the levels `F`.** This is `level_moves` for any set `S` of the histories. Only in the selected histories the body needs a state of its own, and this state lies within `F`. Some quantity of the body with a size of at most one changes in them by more than `c` times the strength with which the light acts on the body in them, up to `δ`. -/
theorem level_moves_in (sp : Spaced f s γ) (hu : Orthonormal ℂ u) (total : ∀ x : Q, (∀ n, ⟪u n, x⟫_ℂ = 0) → x = 0) (e : ι → ℝ) (a : κ → Q →L[ℂ] Q) {i : κ} (hi : i ∈ s) {F : Finset ι} (wakes : Wakes u e a s f (f i) F) {G : ℝ} (G0 : 0 ≤ G) (aG : ∑ k ∈ s, ‖a k‖ ≤ G) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ ∀ (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (N : κ → ℕ) (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → Q),
      Inside E → Free E P R → Turns u e P → Feels E a g s → ∑ k ∈ s, ‖g k‖ ≤ G → (∀ v, Continuous fun t => R t v) → (∀ x, U 0 x = x) → Waves f R U g N s T ε χ w ρ →
      ∀ S : Finset J, (∀ j ∈ S, ‖q j‖ = 1 ∧ beside (E (step (q j) (q j))) (χ j) = χ j ∧ within u F (q j) = q j) → ∃ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ c * ∑ j ∈ S, might a s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 - δ < change U χ S (beside (E B)) t := by
  obtain ⟨c, c0, all⟩ := level_moves (W := W) sp hu total e a hi wakes G0 aG
  refine ⟨c, c0, fun δ δ0 => ?_⟩
  obtain ⟨T, ε, T0, ε0, all⟩ := all (δ / 2) (by positivity)
  set l := min 1 (δ / (2 * (c * (G + 1)))) with hl
  have l0 : 0 < l := lt_min one_pos (by positivity)
  refine ⟨T, ε * √l, T0, mul_pos ε0 (Real.sqrt_pos.mpr l0), fun E P R U g N J _ χ w ρ q hE free turns feels hG cont start wav S hq => ?_⟩
  by_contra none
  push_neg at none
  set p := ∑ j ∈ S, ‖χ j‖ ^ 2 with hp
  have p0 : 0 ≤ p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have p1 : p ≤ 1 := by rw [← wav.chances]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  set r₀ : J → ℝ := fun j => might a s f (f i) (ρ j) (w j) with hr₀
  have ρp : ∑ j ∈ S, r₀ j * ‖χ j‖ ^ 2 ≤ (G + 1) * p := by
    rw [hp, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (((might_small a _ (wav.force_le j)).trans aG).trans (by linarith)) (sq_nonneg _)
  have still : 0 ≤ c * ∑ j ∈ S, r₀ j * ‖χ j‖ ^ 2 - δ := by
    refine le_trans ?_ (none 0 (by rw [norm_zero]; exact zero_le_one) 0 le_rfl T0.le)
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have lp : l ≤ p := by
    by_contra lt
    push_neg at lt
    have k1 := mul_le_mul_of_nonneg_left (ρp.trans (mul_le_mul_of_nonneg_left (lt.le.trans (min_le_right _ _)) (by linarith))) c0.le
    have k2 : c * ((G + 1) * (δ / (2 * (c * (G + 1))))) = δ / 2 := by field_simp
    linarith
  have pp : 0 < p := l0.trans_le lp
  -- the selected histories, with their chances counted anew
  set r : ℂ := (((√p)⁻¹ : ℝ) : ℂ) with hr
  have r2 : ‖r‖ ^ 2 = p⁻¹ := by rw [hr, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt p0]
  have scale : ∀ F : J → Field κ W, ∑ j : S, ‖r • F j‖ ^ 2 = p⁻¹ * ∑ j ∈ S, ‖F j‖ ^ 2 := fun F => by
    rw [← Finset.sum_coe_sort S, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [norm_smul, mul_pow, r2]
  have err : ∀ (F : J → Field κ W) (e : ℝ), 0 ≤ e → ∑ j, ‖F j‖ ^ 2 ≤ (e * (ε * √l)) ^ 2 → ∑ j : S, ‖r • F j‖ ^ 2 ≤ (e * ε) ^ 2 := fun F e e1 hF => by
    rw [scale, inv_mul_le_iff₀ pp]
    refine ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _).trans hF).trans ?_
    rw [← mul_assoc, mul_pow, Real.sq_sqrt l0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right lp (sq_nonneg _)
  have wav' : Waves f R U g N s T ε (fun j : S => r • χ j) (fun j => w j) (fun j => ρ j) := by
    refine ⟨fun j => wav.phases j, fun j => wav.strengths j, ?_, fun t t0 tT k hk => ?_, fun t t0 tT k hk => ?_, fun t t0 tT m hm => ?_⟩
    · rw [scale, inv_mul_cancel₀ pp.ne']
    · have := err (fun j => hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)) 1 zero_le_one (by rw [one_mul]; exact wav.goes t t0 tT k hk)
      rw [one_mul] at this
      refine (Finset.sum_congr rfl fun j _ => ?_).trans_le this
      rw [map_smul, map_smul, smul_sub, smul_comm r]
    · have := err (fun j => dim k (N k) (U t (χ j)) - (ρ j k : ℂ) • U t (χ j)) 1 zero_le_one (by rw [one_mul]; exact wav.keeps t t0 tT k hk)
      rw [one_mul] at this
      refine (Finset.sum_congr rfl fun j _ => ?_).trans_le this
      rw [map_smul, map_smul, smul_sub, smul_comm r]
    · obtain ⟨μ, hμ⟩ := Lawstands.wave_laws cont g s fun j k => (ρ j k : ℂ) * w j k
      have := err (fun j => U t (χ j) - law f (μ j) t (χ j)) t t0 (wav.obeys t t0 tT μ hμ)
      refine (Finset.sum_congr rfl fun j _ => ?_).trans_le this
      rw [Lawstands.one_law (hm j) (hμ j), map_smul, map_smul, smul_sub]
  have has' : Has E (fun j : S => r • χ j) (fun j => q j) := ⟨fun j => (hq j j.2).1, fun j => by rw [map_smul, (hq j j.2).2.1]⟩
  have calm : Calm U E (fun j : S => r • χ j) T (p⁻¹ * (c * ∑ j ∈ S, r₀ j * ‖χ j‖ ^ 2 - δ)) := fun B b1 t t0 tT => by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (none B b1 t t0 tT) (inv_nonneg.mpr p0))
    have m : ∀ (x : Field κ W) t, mean U (r • x) (beside (E B)) t = ((p⁻¹ : ℝ) : ℂ) * mean U x (beside (E B)) t := fun x t => by
      rw [mean, mean, map_smul, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, r2]
    rw [stir, change, ← Finset.sum_coe_sort S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [m, m, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr p0)]
  have k := all E P R U g N S inferInstance _ _ _ _ hE free turns feels hG cont start wav' has' (fun j => (hq j j.2).2.2) _ calm
  have e : ∑ j : S, r₀ j * ‖r • χ j‖ ^ 2 = p⁻¹ * ∑ j ∈ S, r₀ j * ‖χ j‖ ^ 2 := by
    rw [← Finset.sum_coe_sort S, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [norm_smul, mul_pow, r2]; ring
  rw [e] at k
  have k' := mul_le_mul_of_nonneg_left k p0
  have a1 : p * (c * (p⁻¹ * ∑ j ∈ S, r₀ j * ‖χ j‖ ^ 2)) = c * ∑ j ∈ S, r₀ j * ‖χ j‖ ^ 2 := by field_simp
  have a2 : p * (p⁻¹ * (c * ∑ j ∈ S, r₀ j * ‖χ j‖ ^ 2 - δ) + δ / 2) = c * ∑ j ∈ S, r₀ j * ‖χ j‖ ^ 2 - δ + p * (δ / 2) := by field_simp
  rw [a1, a2] at k'
  nlinarith

#print axioms own_steps
#print axioms weighed_own
#print axioms level_moves
#print axioms level_moves_in
end Levelmoves
