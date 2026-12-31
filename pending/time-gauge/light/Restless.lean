import Standstill

/- **Matter stands still only if nothing acts on it.** `Standstill` is applied to a state of light and matter that never changes. By `Populated` it is a mixture of histories, in which the light moves and the matter obeys Schrödinger's equation. The main theorem `restless` says: in these histories at least as much happens to the matter as the light and its own energy do to it. It holds for every such state, for any matter with a bounded interaction, and for finitely many waves with different frequencies. -/
namespace Restless
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn turn_norm)
open Inlight (Evolves drive)
open Stored (same at_smul)
open Waveclocks (Field law beside beside_at energy)
open Atomlight (law_at law_back beside_add beside_smul beside_norm beside_star beside_drive carry)
open Truelight (glow)
open Populated (Moving beside_mul)
open Standstill

section near
variable {J : Type*} [Fintype J] {κ : Type*} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {N M : J → ℝ → V ≃ₗᵢ[ℂ] V} {x : J → V} {t η : ℝ}

/-- If two laws lead to nearly the same states, the means are nearly the same. -/
theorem means_near (one : ∑ j, ‖x j‖ ^ 2 = 1) (η0 : 0 ≤ η) (near : ∑ j, ‖N j t (x j) - M j t (x j)‖ ^ 2 ≤ η ^ 2) (X : V →L[ℂ] V) : ∑ j, ‖mean (N j) (x j) X t - mean (M j) (x j) X t‖ ≤ 2 * ‖X‖ * η := by
  have each : ∀ j, ‖mean (N j) (x j) X t - mean (M j) (x j) X t‖ ≤ 2 * ‖X‖ * (‖x j‖ * ‖N j t (x j) - M j t (x j)‖) := fun j => by
    have e : mean (N j) (x j) X t - mean (M j) (x j) X t = ⟪N j t (x j) - M j t (x j), X (N j t (x j))⟫_ℂ + ⟪M j t (x j), X (N j t (x j) - M j t (x j))⟫_ℂ := by
      rw [mean, mean, map_sub, inner_sub_left, inner_sub_right]; ring
    rw [e]
    have a := (norm_inner_le_norm (𝕜 := ℂ) (N j t (x j) - M j t (x j)) (X (N j t (x j)))).trans (mul_le_mul_of_nonneg_left (X.le_opNorm _) (norm_nonneg _))
    have b := (norm_inner_le_norm (𝕜 := ℂ) (M j t (x j)) (X (N j t (x j) - M j t (x j)))).trans (mul_le_mul_of_nonneg_left (X.le_opNorm _) (norm_nonneg _))
    rw [LinearIsometryEquiv.norm_map] at a b
    refine (norm_add_le _ _).trans ((add_le_add a b).trans (le_of_eq ?_))
    ring
  have cs : ∑ j, ‖x j‖ * ‖N j t (x j) - M j t (x j)‖ ≤ η := by
    refine abs_le_of_sq_le_sq' ?_ η0 |>.2
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [one, one_mul]
    exact near
  refine (Finset.sum_le_sum fun j _ => each j).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left cs (by positivity)

theorem stir_near (one : ∑ j, ‖x j‖ ^ 2 = 1) (η0 : 0 ≤ η) (near : ∑ j, ‖N j t (x j) - M j t (x j)‖ ^ 2 ≤ η ^ 2) (start : ∑ j, ‖N j 0 (x j) - M j 0 (x j)‖ ^ 2 ≤ η ^ 2) (X : V →L[ℂ] V) : stir M x X t ≤ stir N x X t + 4 * η * ‖X‖ := by
  have a := means_near one η0 near X
  have b := means_near one η0 start X
  have c : stir M x X t ≤ stir N x X t + (∑ j, ‖mean (N j) (x j) X t - mean (M j) (x j) X t‖ + ∑ j, ‖mean (N j) (x j) X 0 - mean (M j) (x j) X 0‖) := by
    rw [stir, stir, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have e : mean (M j) (x j) X t - mean (M j) (x j) X 0 = (mean (N j) (x j) X t - mean (N j) (x j) X 0) + (-(mean (N j) (x j) X t - mean (M j) (x j) X t) + (mean (N j) (x j) X 0 - mean (M j) (x j) X 0)) := by ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add (norm_neg _).le le_rfl)))
  linarith

variable [CompleteSpace V] {g : κ → V →L[ℂ] V} {s : Finset κ} {B C : V →L[ℂ] V}

theorem bustle_near (one : ∑ j, ‖x j‖ ^ 2 = 1) (η0 : 0 ≤ η) (near : ∑ j, ‖N j t (x j) - M j t (x j)‖ ^ 2 ≤ η ^ 2) (start : ∑ j, ‖N j 0 (x j) - M j 0 (x j)‖ ^ 2 ≤ η ^ 2) {c : ℝ} (c0 : 0 ≤ c) : bustle M x g s B C c t ≤ bustle N x g s B C c t + 4 * η * (c * ‖B‖ + load g s B C) := by
  have h := stir_near one η0 near start
  have sum : ∑ k ∈ s, (stir M x (acts (g k) B) t + stir M x (acts (adjoint (g k)) B) t) ≤ ∑ k ∈ s, (stir N x (acts (g k) B) t + stir N x (acts (adjoint (g k)) B) t) + 4 * η * ∑ k ∈ s, 4 * (‖g k‖ * ‖B‖) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := acts_norm (g k) B
    have h2 := acts_norm (adjoint (g k)) B
    rw [LinearIsometryEquiv.norm_map] at h2
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ 4 * η by positivity)
    linarith [h (acts (g k) B), h (acts (adjoint (g k)) B)]
  have a := mul_le_mul_of_nonneg_left (h B) c0
  rw [bustle, bustle, load]
  linarith [h C]

end near

section linear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {φ : E → F}

/-- A linear map that makes nothing larger can be put into a derivative. -/
theorem through (add : ∀ a b, φ (a + b) = φ a + φ b) (smul : ∀ (c : ℂ) a, φ (c • a) = c • φ a) (small : ∀ a, ‖φ a‖ ≤ ‖a‖) {A : ℝ → E} {A' : E} {t : ℝ} (h : HasDerivAt A A' t) : HasDerivAt (fun t => φ (A t)) (φ A') t :=
  ((LinearMap.mkContinuous (⟨⟨φ, add⟩, smul⟩ : E →ₗ[ℂ] F) 1 fun a => by rw [one_mul]; exact small a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

end linear

section field
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {B C : W →L[ℂ] W}

omit [Countable κ] [CompleteSpace W] in
theorem acts_beside (A B : W →L[ℂ] W) : acts (beside (κ := κ) A) (beside B) = beside (acts A B) := by
  have e : beside (κ := κ) (acts A B) + beside (B * A) = beside (A * B) := by rw [← beside_add, acts, sub_add_cancel]
  rw [eq_sub_of_add_eq e, acts, beside_mul, beside_mul]

omit [CompleteSpace W] in
/-- The rate of a quantity of the matter is the same if there is light beside it. -/
theorem rate_beside (r : Rate R B C) : Rate (law (κ := κ) f R) (beside B) (beside C) := fun t => by
  have e : ∀ (X : W →L[ℂ] W) t, carried (law (κ := κ) f R) (beside X) t = beside (carried R X t) := fun X t => ContinuousLinearMap.ext fun x => same fun n => by
    have tt : conj (turn (-energy f n * t)) * turn (-energy f n * t) = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, turn_norm]; simp
    rw [carried_at, law_back, beside_at, law_at, map_smul, map_smul, smul_smul, tt, one_smul, beside_at, carried_at]
  rw [e C, show carried (law (κ := κ) f R) (beside B) = fun t => beside (carried R B t) from funext (e B)]
  exact through beside_add beside_smul beside_norm (r t)


variable {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {g : κ → W →L[ℂ] W} {N : κ → ℕ} {s : Finset κ} {Φ : Field κ W} {T ε γ : ℝ} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ}

/-- **How much has happened to the matter in the histories** `χ j` from the time zero to the time `t`. `B` is a quantity of the matter and `C` its rate, if the matter is left to itself. It is `c` times the change of the mean of `B`, and the changes of the means of its rates, all added up over the histories. -/
noncomputable def stirred (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (s : Finset κ) (χ : J → Field κ W) (B C : W →L[ℂ] W) (c t : ℝ) : ℝ := bustle (fun _ : J => U) χ (fun k => beside (g k)) s (beside B) (beside C) c t

omit [Countable κ] [CompleteSpace W] in
theorem load_beside : load (fun k => beside (κ := κ) (g k)) s (beside B) (beside C) ≤ load g s B C := by
  refine add_le_add (beside_norm C) (Finset.sum_le_sum fun k _ => ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (beside_norm _) (beside_norm _) (norm_nonneg _) (norm_nonneg _)) (by norm_num)

/-- The law of the matter in the moving light of the history `j`, with the light beside it. -/
theorem follows (h : Moving f R U g N s Φ T ε χ w ρ) {μ : ℝ → W ≃ₗᵢ[ℂ] W} {j : J} (hμ : Evolves R μ (drive g (fun k => -f k) s fun k => ρ j k * w j k)) : Evolves (law (κ := κ) f R) (law f μ) (drive (fun k => beside (g k)) (fun k => -f k) s fun k => ρ j k * w j k) := by
  have := carry (κ := κ) (f := f) hμ (fun t => Truelight.drive_le g _ s (h.force_le j) t) fun t => by rw [beside_star, hμ.sym]
  simpa only [beside_drive] using this

theorem square_zero {a : ℝ} : (0 * a) ^ 2 = 0 := by rw [zero_mul]; norm_num

/-- What is left as an error for the time `T` and the error `ε` of the histories. -/
noncomputable def slack (g : κ → W →L[ℂ] W) (s : Finset κ) (B C : W →L[ℂ] W) (T ε γ c : ℝ) : ℝ := 4 * (T * ε) * (c * ‖B‖ + load g s B C) + (2 * ‖B‖ + 2 * (load g s B C / γ)) / T

variable [DecidableEq κ]

omit [DecidableEq κ] in
/-- The histories with the laws of the matter in them. -/
theorem laws (h : Moving f R U g N s Φ T ε χ w ρ) (cont : ∀ v, Continuous fun t => R t v) (T0 : 0 < T) (e0 : 0 ≤ ε) : ∃ μ : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves (law (κ := κ) f R) (law f (μ j)) (drive (fun k => beside (g k)) (fun k => -f k) s fun k => ρ j k * w j k)) ∧
    (∀ t, 0 ≤ t → t ≤ T → ∑ j, ‖U t (χ j) - law f (μ j) t (χ j)‖ ^ 2 ≤ (T * ε) ^ 2) ∧ ∀ X : Field κ W →L[ℂ] Field κ W, ∀ j, mean (law f (μ j)) (χ j) X 0 = mean U (χ j) X 0 := by
  obtain ⟨μ, hμ⟩ := Lawstands.wave_laws cont g s fun j k => (ρ j k : ℂ) * w j k
  refine ⟨μ, fun j => follows h (hμ j), fun t t0 tT => (h.obeys t t0 tT μ hμ).trans (pow_le_pow_left₀ (mul_nonneg t0 e0) (mul_le_mul_of_nonneg_right tT e0) 2), fun X j => ?_⟩
  have z := h.obeys 0 le_rfl T0.le μ hμ
  rw [square_zero] at z
  have n := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ((Finset.single_le_sum (f := fun j => ‖U 0 (χ j) - law f (μ j) 0 (χ j)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans z) (sq_nonneg _))
  rw [mean, mean, sub_eq_zero.mp (norm_eq_zero.mp n)]

omit [Countable κ] [DecidableEq κ] [CompleteSpace W] in
theorem slack_ge {c : ℝ} (c0 : 0 ≤ c) (T0 : 0 < T) (e0 : 0 ≤ ε) (γ0 : 0 < γ) : 4 * (T * ε) * (c * ‖beside (κ := κ) B‖ + load (fun k => beside (κ := κ) (g k)) s (beside B) (beside C)) + (2 * ‖beside (κ := κ) B‖ + 2 * (load (fun k => beside (κ := κ) (g k)) s (beside B) (beside C) / γ)) / T ≤ slack g s B C T ε γ c := by
  have l := load_beside (κ := κ) (g := g) (s := s) (B := B) (C := C)
  have b := beside_norm (κ := κ) B
  have te := mul_nonneg T0.le e0
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left b c0) l) (by positivity)) (div_le_div_of_nonneg_right ?_ T0.le)
  linarith [div_le_div_of_nonneg_right l γ0.le]

/-- **If hardly anything happens to the matter in the histories, the light does hardly anything to it.** -/
theorem told_light (h : Moving f R U g N s Φ T ε χ w ρ) (cont : ∀ v, Continuous fun t => R t v) (T0 : 0 < T) (e0 : 0 ≤ ε) (r : Rate R B C) (ap : Apart f s γ) {i : κ} (hi : i ∈ s) {Y : ℝ} (calm : ∀ t, 0 ≤ t → t ≤ T → stirred U g s χ B C (f i) t ≤ Y) :
    ∑ j, ρ j i * ‖mean U (χ j) (beside (acts (g i) B)) 0‖ ≤ Y + slack g s B C T ε γ (f i) := by
  obtain ⟨μ, hμ, near, start⟩ := laws h cont T0 e0
  have fi := (ap.pos.trans_le (ap.high i hi)).le
  have k := still_light hμ (fun j k => h.force_le j k) h.chances (rate_beside r) ap hi T0 fun t t0 tT => (bustle_near h.chances (mul_nonneg T0.le e0) (near t t0 tT) (near 0 le_rfl T0.le) fi).trans (add_le_add (calm t t0 tT) le_rfl)
  have e : ∑ j, ρ j i * ‖mean U (χ j) (beside (acts (g i) B)) 0‖ = ∑ j, ‖(ρ j i : ℂ) * w j i‖ * ‖mean (law f (μ j)) (χ j) (acts (beside (g i)) (beside B)) 0‖ := Finset.sum_congr rfl fun j _ => by
    rw [start, acts_beside, norm_mul, h.phases, mul_one, Complex.norm_real, Real.norm_of_nonneg (h.strengths j i).1]
  rw [e]
  refine k.trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (slack_ge fi T0 e0 ap.pos)

/-- **If hardly anything happens to the matter in the histories, it would hardly change without the light either.** -/
theorem told_alone (h : Moving f R U g N s Φ T ε χ w ρ) (cont : ∀ v, Continuous fun t => R t v) (T0 : 0 < T) (e0 : 0 ≤ ε) (r : Rate R B C) (ap : Apart f s γ) {Y : ℝ} (calm : ∀ t, 0 ≤ t → t ≤ T → stirred U g s χ B C 0 t ≤ Y) :
    ∑ j, ‖mean U (χ j) (beside C) 0‖ ≤ Y + slack g s B C T ε γ 0 := by
  obtain ⟨μ, hμ, near, start⟩ := laws h cont T0 e0
  have k := still_alone hμ (fun j k => h.force_le j k) h.chances (rate_beside r) ap T0 fun t t0 tT => (bustle_near h.chances (mul_nonneg T0.le e0) (near t t0 tT) (near 0 le_rfl T0.le) le_rfl).trans (add_le_add (calm t t0 tT) le_rfl)
  refine ((Finset.sum_congr rfl fun j _ => by rw [start]).trans_le k).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (slack_ge le_rfl T0 e0 ap.pos)

omit [DecidableEq κ] in
/-- Smaller errors are allowed. -/
theorem less (h : Moving f R U g N s Φ T ε χ w ρ) (e0 : 0 ≤ ε) {δ : ℝ} (le : ε ≤ δ) : Moving f R U g N s Φ T δ χ w ρ where
  phases := h.phases
  strengths := h.strengths
  chances := h.chances
  goes t t0 tT k hk := (h.goes t t0 tT k hk).trans (pow_le_pow_left₀ e0 le 2)
  keeps t t0 tT k hk := (h.keeps t t0 tT k hk).trans (pow_le_pow_left₀ e0 le 2)
  shows t t0 tT B := (h.shows t t0 tT B).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))
  obeys t t0 tT m hm := (h.obeys t t0 tT m hm).trans (pow_le_pow_left₀ (mul_nonneg t0 e0) (mul_le_mul_of_nonneg_left le t0) 2)

end field

section choose_
variable {κ : Type*} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

omit [CompleteSpace W] in
theorem load_le {g : κ → W →L[ℂ] W} {s : Finset κ} {B C : W →L[ℂ] W} {G b c : ℝ} (G0 : 0 ≤ G) (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (hB : ‖B‖ ≤ b) (hC : ‖C‖ ≤ c) : load g s B C ≤ c + 4 * (G * b) := by
  refine add_le_add hC ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hG hB (norm_nonneg _) G0) (by norm_num)

omit [CompleteSpace W] in
/-- For a long time and small errors nothing is left of the error, for all quantities up to a given size. -/
theorem no_slack {G b c F γ δ : ℝ} (G0 : 0 ≤ G) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (F0 : 0 ≤ F) (γ0 : 0 < γ) (δ0 : 0 < δ) : ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ ε ≤ δ ∧ ∀ (g : κ → W →L[ℂ] W) (s : Finset κ) (B C : W →L[ℂ] W) (v : ℝ), ∑ k ∈ s, ‖g k‖ ≤ G → ‖B‖ ≤ b → ‖C‖ ≤ c → 0 ≤ v → v ≤ F → slack g s B C T ε γ v < δ := by
  set L := c + 4 * (G * b) with hL
  have L0 : 0 ≤ L := by positivity
  have P0 : 0 ≤ 2 * b + 2 * (L / γ) := by positivity
  set T := (2 * b + 2 * (L / γ)) * (4 / δ) + 1 with hT
  have T0 : 0 < T := by positivity
  have Q0 : 0 < 4 * T * (F * b + L) + 1 := by positivity
  refine ⟨T, min δ (δ / 4 / (4 * T * (F * b + L) + 1)), T0, lt_min δ0 (by positivity), min_le_left _ _, fun g s B C v hG hB hC v0 vF => ?_⟩
  set ε := min δ (δ / 4 / (4 * T * (F * b + L) + 1)) with hε
  have ε0 : 0 ≤ ε := (lt_min δ0 (by positivity)).le
  have l := load_le G0 hG hB hC
  rw [← hL] at l
  have first : 4 * (T * ε) * (v * ‖B‖ + load g s B C) ≤ δ / 4 := by
    have a : v * ‖B‖ + load g s B C ≤ F * b + L := add_le_add (mul_le_mul vF hB (norm_nonneg _) F0) l
    have e : ε * (4 * T * (F * b + L) + 1) ≤ δ / 4 := (mul_le_mul_of_nonneg_right (min_le_right _ _) Q0.le).trans_eq (div_mul_cancel₀ _ Q0.ne')
    have m := mul_le_mul_of_nonneg_left a (show 0 ≤ 4 * (T * ε) by positivity)
    nlinarith
  have second : (2 * ‖B‖ + 2 * (load g s B C / γ)) / T ≤ δ / 4 := by
    rw [div_le_iff₀ T0]
    have a : 2 * ‖B‖ + 2 * (load g s B C / γ) ≤ 2 * b + 2 * (L / γ) := by linarith [div_le_div_of_nonneg_right l γ0.le]
    refine a.trans ?_
    have e : δ / 4 * T = (2 * b + 2 * (L / γ)) + δ / 4 := by rw [hT]; field_simp
    rw [e]
    linarith
  rw [slack]
  linarith

end choose_

section main
variable {κ : Type*} [Countable κ] [DecidableEq κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {s : Finset κ} {γ : ℝ}

/-- **Matter stands still only if nothing acts on it.** Any matter acts on finitely many waves of the light with different frequencies, with the true strength (up to `N k` quanta). Choose a size for the quantities `B` of the matter and for their rates `C`, and an error `δ`. Then there are a time `T` and a number `N₀` of quanta with the following property. Take *any* state `Φ` of light and matter that never changes, if the waves are measured in units of at least `N₀` quanta. It is a mixture of histories, in which the waves go on and the matter obeys Schrödinger's equation (`Moving`). And for every quantity `B`:

* at some time up to `T` at least as much has happened to `B` and its rates (`stirred`) as the wave `i` does to `B`. This is the mean of `g i * B - B * g i` in each history, times the strength of the wave there, added up over the histories.
* At some time up to `T` at least as much has happened as belongs to the rate `C` that `B` has without the light.

Both hold up to `δ`. So where nothing happens, neither the light nor the energy of the matter does anything to the state of the matter. -/
theorem restless (ap : Apart f s γ) {G b c δ : ℝ} (G0 : 0 ≤ G) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (δ0 : 0 < δ) : ∃ T : ℝ, 0 < T ∧ ∃ N₀ : ℕ, ∀ (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (N : κ → ℕ) (Φ : Field κ W),
    (∀ v, Continuous fun t => R t v) → (Evolves (law f R) U fun _ => glow g N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → ∑ k ∈ s, ‖g k‖ ≤ G →
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ), Moving f R U g N s Φ T δ χ w ρ ∧ ∀ B C : W →L[ℂ] W, Rate R B C → ‖B‖ ≤ b → ‖C‖ ≤ c →
      (∀ i ∈ s, ∃ t, 0 ≤ t ∧ t ≤ T ∧ ∑ j, ρ j i * ‖mean U (χ j) (beside (acts (g i) B)) 0‖ - δ ≤ stirred U g s χ B C (f i) t) ∧
      ∃ t, 0 ≤ t ∧ t ≤ T ∧ ∑ j, ‖mean U (χ j) (beside C) 0‖ - δ ≤ stirred U g s χ B C 0 t := by
  have F0 : 0 ≤ ∑ k ∈ s, f k := Finset.sum_nonneg fun k hk => (ap.pos.trans_le (ap.high k hk)).le
  obtain ⟨T, ε, T0, ε0, le, small⟩ := no_slack (κ := κ) (W := W) G0 b0 c0 F0 ap.pos δ0
  obtain ⟨N₀, all⟩ := Populated.moving (κ := κ) (W := W) T0.le G0 ε0
  refine ⟨T, T0, N₀, fun R U g N Φ cont hU one rest big hG => ?_⟩
  obtain ⟨J, i, χ, w, ρ, h⟩ := all f R U g N s Φ hU one rest big hG
  refine ⟨J, i, χ, w, ρ, less h ε0.le le, fun B C r hB hC => ⟨fun i hi => ?_, ?_⟩⟩
  · by_contra no
    push_neg at no
    have a := told_light h cont T0 ε0.le r ap hi fun t t0 tT => (no t t0 tT).le
    have b := small g s B C (f i) hG hB hC (ap.pos.trans_le (ap.high i hi)).le (Finset.single_le_sum (fun k hk => (ap.pos.trans_le (ap.high k hk)).le) hi)
    linarith
  · by_contra no
    push_neg at no
    have a := told_alone h cont T0 ε0.le r ap fun t t0 tT => (no t t0 tT).le
    have b := small g s B C 0 hG hB hC le_rfl F0
    linarith

end main

#print axioms means_near
#print axioms stir_near
#print axioms bustle_near
#print axioms through
#print axioms acts_beside
#print axioms rate_beside
#print axioms load_beside
#print axioms follows
#print axioms square_zero
#print axioms laws
#print axioms slack_ge
#print axioms told_light
#print axioms told_alone
#print axioms less
#print axioms load_le
#print axioms no_slack
#print axioms restless
end Restless
