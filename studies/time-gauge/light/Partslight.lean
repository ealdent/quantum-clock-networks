import Askeach
import Lightkept
import Bodybound

/- **The light at a body, in the histories with states of their own, at every time.** The histories of `Lightkept.moving_kept` are divided until every body has a state of its own (`divide_shows`). In each part the light is a classical wave, and the body follows its own law in this wave. `forced` is the whole force of this wave on the body. The mean of the square of what it does to the state of the body, at any time `t`, is nearly what the interaction of this body makes of the state `Φ` (`light_in_parts`). -/
namespace Partslight
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn turn_norm)
open Inlight (Evolves drive)
open Waveclocks (Field law beside hand)
open Truecounts (dim)
open Truelight (glow)
open Atomlight Strength Populated
open Friedmann (step)
open Standstill Restless Onlyeven Samepitch Ownmoves Owndivide Bodylaw Eachbody Bodylight
open Howstrong (felt)
open Askeach

open Strength (pull)
open Bodybound (forced)
open Ownstate (own_shows)

variable {κ : Type*} [Countable κ] {β : Type} {Q : β → Type*} [∀ b, NormedAddCommGroup (Q b)] [∀ b, InnerProductSpace ℂ (Q b)] [∀ b, CompleteSpace (Q b)] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

variable {E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)}
variable {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {g : κ → W →L[ℂ] W} {N : κ → ℕ} {s : Finset κ} {Φ : Field κ W} {P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b} {h : ∀ b, Q b →L[ℂ] Q b} {a : ∀ b, κ → Q b →L[ℂ] Q b} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ} {T ε : ℝ}


section parts
variable [∀ b, FiniteDimensional ℂ (Q b)]

/-- `Askeach.divide` with one conclusion more: for each quantity of a single body, the parts of a history show together exactly what this history shows. -/
theorem divide_shows [DecidableEq β] [Fintype β] (B : Bodies E P h a R g s) {G ε₁ ε₂ y η : ℝ} (T0 : 0 ≤ T) (e2 : 0 ≤ ε₂) (le2 : ε₂ ≤ ε₁) (hl : ε₂ + 2 * G * (G * (2 * ε₂)) ≤ ε) (y0 : 0 ≤ y) (hy : ε₁ ^ 2 + 2 * ε₁ ≤ y ^ 2) (n0 : 0 ≤ η) (hη : G * (2 * ε₁ + (ε₁ + y)) ≤ η) (he : η ≤ ε) (hs : 2 * T * η + 2 * T * ε₁ + ε₁ ≤ ε)
    (hU : Evolves (law f R) U fun _ => glow g N s) (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (aG : ∀ b, ∑ k ∈ s, ‖a b k‖ ≤ G) (M₂ : Moving f R U g N s Φ T ε₂ χ w ρ)
    (str : ∀ k ∈ s, |∑ j, ρ j k * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) Φ⟫_ℂ).re| ≤ ε₂) (lit : ∀ S ⊆ s, ∀ M : κ → W →L[ℂ] W, ∑ k ∈ S, ‖M k‖ ≤ G → |∑ j, ‖felt M N S (χ j)‖ ^ 2 - ‖felt M N S Φ‖ ^ 2| ≤ ε₂) :
    ∃ (I : Type) (_ : Fintype I) (χ' : J × I → Field κ W) (q : J × I → ∀ b, Q b), Common f R U g E a N s Φ T ε χ' (fun x => w x.1) (fun x => ρ x.1) q ∧ ∀ j b X, ∑ i, ⟪χ' (j, i), beside (E b X) (χ' (j, i))⟫_ℂ = ⟪χ j, beside (E b X) (χ j)⟫_ℂ := by
  have e1 : 0 ≤ ε₁ := e2.trans le2
  have G0 : 0 ≤ G := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hG
  have M : Moving f R U g N s Φ T ε₁ χ w ρ := Restless.less M₂ e2 le2
  obtain ⟨I, _, ask⟩ := ask_all (κ := κ) B.inside B.apart Finset.univ
  choose p q A using fun j => ask (χ j)
  set u : J × I → Field κ W := fun x => beside (p x.1 x.2) (χ x.1) with hu
  have ρ1 : ∀ j k, |ρ j k| ≤ 1 := fun j k => abs_le.mpr ⟨by linarith [(M.strengths j k).1], (M.strengths j k).2⟩
  have hS := Truelight.true_strong (f := f) (R := R) g N s (η := ∑ k ∈ s, √(1 / (N k : ℝ))) (fun k hk => Finset.single_le_sum (f := fun k => √(1 / (N k : ℝ))) (fun _ _ => Real.sqrt_nonneg _) hk) hU
  have full : ∀ k, hand (W := W) k * adjoint (hand (W := W) k) = 1 := hS.full
  have small : ∀ k, ‖hand (κ := κ) (W := W) k‖ ≤ 1 := hS.small
  -- the errors of the parts add up to the error of the history
  have err : ∀ (C : Field κ W →L[ℂ] Field κ W), (∀ (B : W →L[ℂ] W) y, C (beside B y) = beside B (C y)) → ∀ (c : J → ℂ) (e : ℝ), ∑ j, ‖C (χ j) - c j • χ j‖ ^ 2 ≤ e → ∑ x, ‖C (u x) - c x.1 • u x‖ ^ 2 ≤ e := fun C com c e h => by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans_le h
    rw [← (A j).full (C (χ j) - c j • χ j)]
    exact Finset.sum_congr rfl fun i _ => by rw [com, ← map_smul, ← map_sub]
  have zh₂ : ∀ k ∈ s, ∑ j, ‖hand k (χ j) - w j k • χ j‖ ^ 2 ≤ ε₂ ^ 2 := fun k hk => by
    have := M₂.goes 0 le_rfl T0 k hk
    simpa only [hU.start, hand_after] using this
  have zd₂ : ∀ k ∈ s, ∑ j, ‖dim k (N k) (χ j) - (ρ j k : ℂ) • χ j‖ ^ 2 ≤ ε₂ ^ 2 := fun k hk => by
    have := M₂.keeps 0 le_rfl T0 k hk
    simpa only [hU.start, dim_after] using this
  have zh : ∀ k ∈ s, ∑ j, ‖hand k (χ j) - w j k • χ j‖ ^ 2 ≤ ε₁ ^ 2 := fun k hk => (zh₂ k hk).trans (pow_le_pow_left₀ e2 le2 2)
  have zd : ∀ k ∈ s, ∑ j, ‖dim k (N k) (χ j) - (ρ j k : ℂ) • χ j‖ ^ 2 ≤ ε₁ ^ 2 := fun k hk => (zd₂ k hk).trans (pow_le_pow_left₀ e2 le2 2)
  have zp : ∀ k ∈ s, ∑ j, ‖adjoint (hand (W := W) k) (χ j) - conj (w j k) • χ j‖ ^ 2 ≤ y ^ 2 := fun k hk =>
    (back_sum (full k) (small k) χ M.chances (fun j => M.phases j k) e1 (zh k hk)).trans hy
  have uh : ∀ k ∈ s, ∑ x, ‖hand k (u x) - w x.1 k • u x‖ ^ 2 ≤ ε₁ ^ 2 := fun k hk => err _ (fun B y => hand_beside B k y) (fun j => w j k) _ (zh k hk)
  have ud : ∀ k ∈ s, ∑ x, ‖dim k (N k) (u x) - (ρ x.1 k : ℂ) • u x‖ ^ 2 ≤ ε₁ ^ 2 := fun k hk => err _ (fun B y => dim_beside B k (N k) y) (fun j => (ρ j k : ℂ)) _ (zd k hk)
  have up : ∀ k ∈ s, ∑ x, ‖adjoint (hand (W := W) k) (u x) - conj (w x.1 k) • u x‖ ^ 2 ≤ y ^ 2 := fun k hk => err _ (fun B y => put_beside B k y) (fun j => conj (w j k)) _ (zp k hk)
  have uu : ∑ x, ‖u x‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_congr rfl fun j _ => (A j).full (χ j)).trans M.chances
  have ob : ∀ t, 0 ≤ t → ∀ m : J × I → ℝ → W ≃ₗᵢ[ℂ] W, (∀ x : J × I, Evolves R (m x) (drive g (fun k => -f k) s fun k => (ρ x.1 k : ℂ) * w x.1 k)) → ∑ x, ‖U t (u x) - law f (m x) t (u x)‖ ^ 2 ≤ (t * η) ^ 2 := fun t t0 m hm =>
    obeys_all g N s hU u (ρ := fun x => ρ x.1) (fun x k => ρ1 x.1 k) (w := fun x => w x.1) (fun x k => M.phases x.1 k) e1 y0 ud uh up hG hη t0 m hm
  choose μ m hμ _ hX using fun j => body_laws (f := f) B fun k => (ρ j k : ℂ) * w j k
  have obμ : ∀ t, 0 ≤ t → ∑ x, ‖U t (u x) - law f (μ x.1) t (u x)‖ ^ 2 ≤ (t * η) ^ 2 := fun t t0 => ob t t0 (fun x => μ x.1) fun x => hμ x.1
  have num : ∀ t, 0 ≤ t → t ≤ T → t * η + ε₁ + t * η ≤ ε := fun t t0 tT => by
    nlinarith [mul_le_mul_of_nonneg_right tT n0, mul_nonneg T0 e1]
  refine ⟨I, inferInstance, u, fun x => q x.1 x.2, ⟨⟨fun x k => M.phases x.1 k, fun x k => M.strengths x.1 k, uu, ?_, ?_, ?_⟩, fun t t0 tT m hm => (ob t t0 m hm).trans (pow_le_pow_left₀ (mul_nonneg t0 n0) (by linarith [num t t0 tT, mul_nonneg t0 n0]) 2), fun b => ⟨fun x => (A x.1).unit b (Finset.mem_univ b) x.2, fun x => (A x.1).own b (Finset.mem_univ b) x.2⟩, ?_, fun k hk => ?_, fun b v => ?_⟩, fun j b X => (A j).shows b X⟩
  · intro t t0 tT k hk
    have st := stays_sharp (V := Field κ W) (C := hand (W := W) k) (fun v => Truecounts.hand_small k v) (c := fun x : J × I => w x.1 k * turn (-f k * t)) (fun x => le_of_eq (by rw [norm_mul, M.phases, turn_norm, mul_one])) (fun x => U t (u x)) (fun x => law f (μ x.1) t (u x)) (mul_nonneg t0 n0) e1 (obμ t t0) (by simpa only [hand_after] using uh k hk)
    exact st.trans (pow_le_pow_left₀ (by positivity) (num t t0 tT) 2)
  · intro t t0 tT k hk
    have st := stays_sharp (V := Field κ W) (C := dim (W := W) k (N k)) (fun v => Truecounts.dim_small k (N k) v) (c := fun x : J × I => (ρ x.1 k : ℂ)) (fun x => by rw [Complex.norm_real]; exact ρ1 x.1 k) (fun x => U t (u x)) (fun x => law f (μ x.1) t (u x)) (mul_nonneg t0 n0) e1 (obμ t t0) (by simpa only [dim_after] using ud k hk)
    exact st.trans (pow_le_pow_left₀ (by positivity) (num t t0 tT) 2)
  · intro t t0 tT m hm
    exact (ob t t0 m hm).trans (pow_le_pow_left₀ (mul_nonneg t0 n0) (mul_le_mul_of_nonneg_left he t0) 2)
  · intro t t0 tT b X
    have Bn : ‖beside (κ := κ) (E b X)‖ ≤ ‖X‖ := ((B.inside b).next (κ := κ)).small X
    have B0 : 0 ≤ ‖beside (κ := κ) (E b X)‖ := (beside (κ := κ) (E b X)).opNorm_nonneg
    have inL : ∀ j (v : Field κ W), ⟪law f (μ j) t v, beside (E b X) (law f (μ j) t v)⟫_ℂ = ⟪v, beside (E b (carried (m j b) X t)) v⟫_ℂ := fun j v => by
      rw [law_beside (hX j b t X) v, LinearIsometryEquiv.inner_map_map]
    have sB : ∑ x, ⟪law f (μ x.1) t (u x), beside (E b X) (law f (μ x.1) t (u x))⟫_ℂ = ∑ j, ⟪law f (μ j) t (χ j), beside (E b X) (law f (μ j) t (χ j))⟫_ℂ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [inL]
      exact (A j).shows b _
    have sA := near_sum (beside (κ := κ) (E b X)) (u := fun x => U t (u x)) (v := fun x => law f (μ x.1) t (u x)) (mul_nonneg t0 n0) (by simp only [LinearIsometryEquiv.norm_map]; exact uu.le) (by simp only [LinearIsometryEquiv.norm_map]; exact uu.le) (obμ t t0)
    have sC := near_sum (beside (κ := κ) (E b X)) (u := fun j => U t (χ j)) (v := fun j => law f (μ j) t (χ j)) (mul_nonneg t0 e1) (by simp only [LinearIsometryEquiv.norm_map]; exact M.chances.le) (by simp only [LinearIsometryEquiv.norm_map]; exact M.chances.le) (M.obeys t t0 tT μ hμ)
    have sD := M.shows t t0 tT (E b X)
    rw [sB] at sA
    refine (chain _ _ _ _ sA sC sD).trans ?_
    have k1 : 2 * (t * η) * ‖beside (κ := κ) (E b X)‖ ≤ 2 * (T * η) * ‖X‖ := mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_right tT n0]) Bn B0 (by positivity)
    have k2 : 2 * (t * ε₁) * ‖beside (κ := κ) (E b X)‖ ≤ 2 * (T * ε₁) * ‖X‖ := mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_right tT e1]) Bn B0 (by positivity)
    have k3 : ε₁ * ‖E b X‖ ≤ ε₁ * ‖X‖ := mul_le_mul_of_nonneg_left ((B.inside b).small X) e1
    have k4 := mul_le_mul_of_nonneg_right hs (norm_nonneg X)
    linarith
  · have e : ∑ x : J × I, ρ x.1 k * ‖u x‖ ^ 2 = ∑ j, ρ j k * ‖χ j‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun j _ => by rw [← (A j).full (χ j), Finset.mul_sum]
    rw [e]
    exact (str k hk).trans (le2.trans (by nlinarith [mul_nonneg T0 n0, mul_nonneg T0 e1]))
  · have hS := Finset.filter_subset (fun k => f k = v) s
    have aS : ∑ k ∈ s.filter (fun k => f k = v), ‖a b k‖ ≤ G := (Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => norm_nonneg _).trans (aG b)
    have h1 := light_same (N := N) (u := u) (q := fun x => q x.1 x.2 b) (B.inside b) hS G0 e2 aS M.chances M.phases ρ1 zh₂ zd₂ ⟨fun x => (A x.1).unit b (Finset.mem_univ b) x.2, fun x => (A x.1).own b (Finset.mem_univ b) x.2⟩ fun j X => (A j).shows b X
    have h2 := lit _ hS (fun k => E b (a b k)) ((Finset.sum_le_sum fun k _ => (B.inside b).small _).trans aS)
    exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans (by linarith))

end parts

section light

omit [Countable κ] in
/-- The force of a classical wave on a body, seen in the whole. -/
theorem force_whole {b : β} (hE : Inside (E b)) (c : κ → ℂ) (t : ℝ) : E b (drive (a b) (fun k => -f k) s c t) = drive (fun k => E b (a b k)) (fun k => -f k) s c t := by
  have sum : ∀ F : κ → Q b →L[ℂ] Q b, E b (∑ k ∈ s, F k) = ∑ k ∈ s, E b (F k) := fun F =>
    map_sum (⟨⟨E b, hE.add⟩, fun c A => hE.smul c A⟩ : (Q b →L[ℂ] Q b) →ₗ[ℂ] (W →L[ℂ] W)) F s
  rw [drive, drive, sum]
  exact Finset.sum_congr rfl fun k _ => by rw [hE.add, hE.smul, hE.star, hE.smul]

/-- **In one history.** The parts `u i` of the history `x` show what `x` shows. The body has the state `q i` in the part `i`, and this state follows the law `m` of the body. Then the mean square of what an operator `X` does to these states at the time `t` is the square of what `X` does to the whole at this time. -/
theorem one_history {b : β} (hE : Inside (E b)) {m : ℝ → Q b ≃ₗᵢ[ℂ] Q b} {μ : ℝ → W ≃ₗᵢ[ℂ] W} (free : Free (E b) m μ) {x : Field κ W} {I : Type} [Fintype I] {u : I → Field κ W} {q : I → Q b} (own : ∀ i, beside (E b (step (q i) (q i))) (u i) = u i)
    (shows : ∀ X, ∑ i, ⟪u i, beside (E b X) (u i)⟫_ℂ = ⟪x, beside (E b X) x⟫_ℂ) (X : Q b →L[ℂ] Q b) (t : ℝ) : ∑ i, ‖u i‖ ^ 2 * ‖X (m t (q i))‖ ^ 2 = ‖beside (κ := κ) (E b X) (law f μ t x)‖ ^ 2 := by
  rw [force_size hE, law_beside (free t (adjoint X * X)) x, LinearIsometryEquiv.inner_map_map, ← shows, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [own_shows hE (own i), Complex.re_ofReal_mul, carried_at, ← LinearIsometryEquiv.inner_map_map (m t), LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.mul_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The numbers in `light_in_parts`. -/
theorem numbers {T G d y η ε : ℝ} (T0 : 0 ≤ T) (G0 : 0 ≤ G) (d0 : 0 ≤ d) (y0 : 0 ≤ y) (hη : G * (2 * d + (d + y)) ≤ η) (he : η ≤ ε) (hs : 2 * T * η + 2 * T * d + d ≤ ε) : 2 * (2 * G) * (2 * G * (T * d) + 2 * G * (y + d)) + d ≤ (12 * G + 1) * ε := by
  have a : G * d ≤ η := by nlinarith [mul_nonneg G0 d0, mul_nonneg G0 y0]
  have b : G * (y + d) ≤ η := by nlinarith [mul_nonneg G0 d0]
  have c := mul_le_mul_of_nonneg_left a T0
  have e : 0 ≤ T * d := mul_nonneg T0 d0
  have η0 : 0 ≤ η := le_trans (mul_nonneg G0 d0) a
  have Tη : 0 ≤ T * η := mul_nonneg T0 η0
  have k : 2 * G * (T * d) + 2 * G * (y + d) ≤ 3 * ε := by nlinarith
  have k' := mul_le_mul_of_nonneg_left k G0
  nlinarith

/-- **The light acts on a body in the histories as strongly as in the state, at every time.** The assumptions about `χ` are those of `Lightkept.moving_kept` with the error `d`. The histories are divided into parts `u` in which the body `b` has the states `q`. The body follows its own law in the classical wave of the history. -/
theorem light_in_parts [∀ b, FiniteDimensional ℂ (Q b)] (B : Bodies E P h a R g s) {G d y η : ℝ} (T0 : 0 ≤ T) (d0 : 0 ≤ d) (y0 : 0 ≤ y) (hy : d ^ 2 + 2 * d ≤ y ^ 2) (hη : G * (2 * d + (d + y)) ≤ η) (he : η ≤ ε) (hs : 2 * T * η + 2 * T * d + d ≤ ε)
    {b : β} (aG : ∑ k ∈ s, ‖a b k‖ ≤ G) (M : Moving f R U g N s Φ T d χ w ρ)
    (lit : ∀ t, 0 ≤ t → t ≤ T → ∀ M : κ → W →L[ℂ] W, ∑ k ∈ s, ‖M k‖ ≤ G → |∑ j, ‖glow M N s (U t (χ j))‖ ^ 2 - ‖glow M N s Φ‖ ^ 2| ≤ d)
    {I : Type} [Fintype I] {u : J × I → Field κ W} {q : J × I → Q b} (own : ∀ x, beside (E b (step (q x) (q x))) (u x) = u x) (shows : ∀ j X, ∑ i, ⟪u (j, i), beside (E b X) (u (j, i))⟫_ℂ = ⟪χ j, beside (E b X) (χ j)⟫_ℂ)
    {m : J × I → ℝ → Q b ≃ₗᵢ[ℂ] Q b} (hm : ∀ x, Evolves (P b) (m x) (drive (a b) (fun k => -f k) s fun k => ρ x.1 k * w x.1 k)) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    |∑ x, ‖u x‖ ^ 2 * ‖forced (a b) f s (fun x k => (ρ x.1 k : ℂ) * w x.1 k) t x (m x t (q x))‖ ^ 2 - ‖glow (fun k => E b (a b k)) N s Φ‖ ^ 2| ≤ (12 * G + 1) * ε := by
  have G0 : 0 ≤ G := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans aG
  have hE := B.inside b
  have ρ1 : ∀ j k, |ρ j k| ≤ 1 := fun j k => abs_le.mpr ⟨by linarith [(M.strengths j k).1], (M.strengths j k).2⟩
  have eG : ∑ k ∈ s, ‖E b (a b k)‖ ≤ G := (Finset.sum_le_sum fun k _ => hE.small _).trans aG
  choose μ m' hμ hm' free using fun j => body_laws (f := f) B fun k => (ρ j k : ℂ) * w j k
  -- the classical force in the history `j`
  let F : J → Field κ W →L[ℂ] Field κ W := fun j => beside (E b (drive (a b) (fun k => -f k) s (fun k => (ρ j k : ℂ) * w j k) t))
  have hF : ∀ j, F j = drive (fun k => beside (E b (a b k))) (fun k => -f k) s (fun k => (ρ j k : ℂ) * w j k) t := fun j => by
    show beside (E b _) = _
    rw [force_whole hE, beside_drive]
  have Fs : ∀ j, ‖F j‖ ≤ 2 * G := fun j => by
    refine ((beside_norm _).trans (hE.small _)).trans ((Truelight.drive_le (a b) _ s (M.force_le j) t).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left aG zero_le_two
  have left : ∑ x, ‖u x‖ ^ 2 * ‖forced (a b) f s (fun x k => (ρ x.1 k : ℂ) * w x.1 k) t x (m x t (q x))‖ ^ 2 = ∑ j, ‖F j (law f (μ j) t (χ j))‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← one_history hE (free j b) (fun i => own (j, i)) (shows j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Lawstands.one_law (hm (j, i)) (hm' j b), forced]
  -- the hands and the strengths at the time `t`
  obtain ⟨U₂, hU₂, -, -⟩ := Lawstands.true_law (f := f) (R := R) B.cont (fun k => E b (a b k)) N s
  have hS := Truelight.true_strong (f := f) (R := R) (fun k => E b (a b k)) N s (η := ∑ k ∈ s, √(1 / (N k : ℝ))) (fun k hk => Finset.single_le_sum (f := fun k => √(1 / (N k : ℝ))) (fun _ _ => Real.sqrt_nonneg _) hk) hU₂
  have full : ∀ k, hand (W := W) k * adjoint (hand (W := W) k) = 1 := hS.full
  have small : ∀ k, ‖hand (κ := κ) (W := W) k‖ ≤ 1 := hS.small
  have chance : ∑ j, ‖U t (χ j)‖ ^ 2 = 1 := by simp only [LinearIsometryEquiv.norm_map]; exact M.chances
  have back : ∀ k ∈ s, ∑ j, ‖adjoint (hand (W := W) k) (U t (χ j)) - conj (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2 := fun k hk =>
    (back_sum (full k) (small k) (fun j => U t (χ j)) chance (fun j => by rw [norm_mul, M.phases, turn_norm, mul_one]) d0 (M.goes t t0 tT k hk)).trans hy
  have dy : d ≤ y := by nlinarith
  have fore : ∀ k ∈ s, ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2 := fun k hk => (M.goes t t0 tT k hk).trans (pow_le_pow_left₀ d0 dy 2)
  have near₁ := hS.forced (fun j => U t (χ j)) ρ ρ1 w M.phases t y0 d0 back fore (M.keeps t t0 tT)
  have bG : ∑ k ∈ s, ‖beside (κ := κ) (E b (a b k))‖ ≤ G := (Finset.sum_le_sum fun k _ => beside_norm _).trans eG
  have near₁' : ∑ j, ‖F j (U t (χ j)) - glow (fun k => E b (a b k)) N s (U t (χ j))‖ ^ 2 ≤ (2 * G * (y + d)) ^ 2 := by
    refine (Finset.sum_congr rfl fun j _ => ?_).trans_le (near₁.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bG zero_le_two) (by positivity)) 2))
    rw [hF, Truelight.glow_pull, norm_sub_rev, ContinuousLinearMap.sub_apply]
  have near₂ : ∑ j, ‖F j (law f (μ j) t (χ j)) - F j (U t (χ j))‖ ^ 2 ≤ (2 * G * (T * d)) ^ 2 := by
    refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (?_ : _ ≤ 2 * G * ‖U t (χ j) - law f (μ j) t (χ j)‖) 2).trans ?_
    · rw [← map_sub, norm_sub_rev (U t (χ j))]
      exact ((F j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (Fs j) (norm_nonneg _))
    · simp only [mul_pow]
      rw [← Finset.mul_sum, ← mul_pow, ← mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left ((M.obeys t t0 tT μ hμ).trans (pow_le_pow_left₀ (mul_nonneg t0 d0) (mul_le_mul_of_nonneg_right tT d0) 2)) (by positivity)
  have cap : ∀ X : J → Field κ W, (∀ j, ‖X j‖ ≤ 2 * G * ‖χ j‖) → ∑ j, ‖X j‖ ^ 2 ≤ (2 * G) ^ 2 := fun X hX => by
    refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hX j) 2).trans_eq ?_
    simp only [mul_pow]
    rw [← Finset.mul_sum, M.chances, mul_one]
  have cF : ∀ j v, ‖F j v‖ ≤ 2 * G * ‖v‖ := fun j v => ((F j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (Fs j) (norm_nonneg _))
  have cg : ‖glow (fun k => E b (a b k)) N s‖ ≤ 2 * G := by rw [Truelight.glow_pull]; exact Glowkept.pull_size hS bG
  have c1 := cap (fun j => F j (law f (μ j) t (χ j))) fun j => (cF j _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  have c2 := cap (fun j => F j (U t (χ j))) fun j => (cF j _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  have c3 := cap (fun j => glow (fun k => E b (a b k)) N s (U t (χ j))) fun j => (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right cg (norm_nonneg _)).trans_eq (by rw [LinearIsometryEquiv.norm_map]))
  have G2 : 0 ≤ 2 * G := by positivity
  have s2 := Nearlykept.sizes_near G2 (by positivity) c1 c2 near₂
  have s1 := Nearlykept.sizes_near G2 (by positivity) c2 c3 near₁'
  have s0 := lit t t0 tT (fun k => E b (a b k)) eG
  rw [left]
  refine (abs_sub_le _ (∑ j, ‖glow (fun k => E b (a b k)) N s (U t (χ j))‖ ^ 2) _).trans ((add_le_add ((abs_sub_le _ (∑ j, ‖F j (U t (χ j))‖ ^ 2) _).trans (add_le_add s2 s1)) s0).trans ?_)
  have := numbers T0 G0 d0 y0 hη he hs
  linarith

end light

#print axioms divide_shows
#print axioms force_whole
#print axioms one_history
#print axioms numbers
#print axioms light_in_parts
end Partslight
