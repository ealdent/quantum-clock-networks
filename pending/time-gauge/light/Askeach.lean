import Bodylight
import Ownfiner

/- **Several bodies are asked for a state of their own, one after the other.** The bodies `b` are parts of something larger, `W`, and their quantities commute (`Bodies`). Take a state of light and `W`. Ask the first body for its state, in a basis in which its reduced state is diagonal. Then ask the second body in each of the parts, and so on (`ask_all`). In each part every body has a state of its own. The parts add up to the state, and for the quantities of each single body they show together what the state shows. They need not show what the state shows for quantities of two bodies together. If two bodies are entangled with each other in a history, this is lost, and no division into such parts can keep it. `divide` does this with all histories of `Populated.Moving`. -/
namespace Askeach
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

variable {κ : Type*} [Countable κ] {β : Type} {Q : β → Type*} [∀ b, NormedAddCommGroup (Q b)] [∀ b, InnerProductSpace ℂ (Q b)] [∀ b, CompleteSpace (Q b)] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **Bodies that act on the same light and not on each other.** `E b` puts the quantities of the body `b` into the larger thing `W`. `R` is the law of `W` without the light, and `g k` is what everything in `W` does when it takes a quantum out of the wave `k`.

* `apart`: quantities of two bodies commute.
* `free`: without the light, the body `b` goes by its own law `P b`, which has the energy `h b`.
* `feels`: of all that acts on the light, only `a b k` acts on the body `b`.

`W` can contain other things as well, and they can act on the light too. -/
structure Bodies (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b) (h : ∀ b, Q b →L[ℂ] Q b) (a : ∀ b, κ → Q b →L[ℂ] Q b) (R : ℝ → W ≃ₗᵢ[ℂ] W) (g : κ → W →L[ℂ] W) (s : Finset κ) : Prop where
  inside : ∀ b, Inside (E b)
  apart : ∀ b b', b ≠ b' → ∀ X Y, E b X * E b' Y = E b' Y * E b X
  free : ∀ b, Free (E b) (P b) R
  energy : ∀ b, (∀ v, Continuous fun t => P b t v) ∧ adjoint (h b) = h b ∧ ∀ w t, HasDerivAt (fun t => (P b t).symm w) (Complex.I • (P b t).symm (h b w)) t
  cont : ∀ v, Continuous fun t => R t v
  begins : ∀ v, R 0 v = v
  feels : ∀ b, Feels (E b) (a b) g s

variable {E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)}

/-- **The state `x` in parts, in which the bodies of `S` have states of their own.** The part `i` is `beside (p i) x`, and the body `b` is in the state `q i b` in it. -/
structure Asked (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (S : Finset β) (x : Field κ W) {I : Type} [Fintype I] (p : I → W →L[ℂ] W) (q : I → ∀ b, Q b) : Prop where
  full : ∀ y : Field κ W, ∑ i, ‖beside (p i) y‖ ^ 2 = ‖y‖ ^ 2
  adds : ∀ y : Field κ W, ∑ i, beside (p i) y = y
  shows : ∀ b X, ∑ i, ⟪beside (p i) x, beside (E b X) (beside (p i) x)⟫_ℂ = ⟪x, beside (E b X) x⟫_ℂ
  unit : ∀ b ∈ S, ∀ i, ‖q i b‖ = 1
  own : ∀ b ∈ S, ∀ i, beside (E b (step (q i b) (q i b))) (beside (p i) x) = beside (p i) x

variable [∀ b, FiniteDimensional ℂ (Q b)]

/-- **All bodies can be asked, one after the other.** -/
theorem ask_all [DecidableEq β] (hE : ∀ b, Inside (E b)) (apart : ∀ b b', b ≠ b' → ∀ X Y, E b X * E b' Y = E b' Y * E b X) (S : Finset β) : ∃ (I : Type) (_ : Fintype I), ∀ x : Field κ W, ∃ (p : I → W →L[ℂ] W) (q : I → ∀ b, Q b), Asked E S x p q := by
  induction S using Finset.induction_on with
  | empty =>
    have one : ∀ y : Field κ W, beside (κ := κ) (1 : W →L[ℂ] W) y = y := fun y => by rw [Uneventful.beside_one, ContinuousLinearMap.one_apply]
    exact ⟨Unit, inferInstance, fun x => ⟨fun _ => 1, fun _ _ => 0, ⟨fun y => by simp [one], fun y => by simp [one], fun b X => by simp [one], fun b hb => absurd hb (Finset.notMem_empty b), fun b hb => absurd hb (Finset.notMem_empty b)⟩⟩⟩
  | insert c S hc ih =>
    obtain ⟨I, _, ih⟩ := ih
    refine ⟨I × Fin (Module.finrank ℂ (Q c)), inferInstance, fun x => ?_⟩
    obtain ⟨p, q, A⟩ := ih x
    choose r unit all show_ using fun i => divides_beside (κ := κ) (hE c) (beside (p i) x)
    have split : ∀ i l (y : Field κ W), beside (κ := κ) (E c (step (r i l) (r i l)) * p i) y = beside (E c (step (r i l) (r i l))) (beside (p i) y) := fun i l y => by rw [beside_mul, ContinuousLinearMap.mul_apply]
    have swap : ∀ b, c ≠ b → ∀ X Y (y : Field κ W), beside (κ := κ) (E c X) (beside (E b Y) y) = beside (E b Y) (beside (E c X) y) := fun b ne X Y y => by
      rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, ← beside_mul, ← beside_mul, apart c b ne]
    refine ⟨fun x => E c (step (r x.1 x.2) (r x.1 x.2)) * p x.1, fun x => Function.update (q x.1) c (r x.1 x.2), ⟨fun y => ?_, fun y => ?_, fun b X => ?_, fun b hb x => ?_, fun b hb z => ?_⟩⟩
    · rw [Fintype.sum_prod_type, ← A.full y]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [split]
      exact parts_beside (hE c) (unit i) (all i) _
    · rw [Fintype.sum_prod_type]
      conv_rhs => rw [← A.adds y]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [split]
      exact parts_add (hE c) (all i) _
    · rw [Fintype.sum_prod_type, ← A.shows b X]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [split]
      by_cases e : c = b
      · subst e; exact show_ i X
      · have hn := (hE c).next (κ := κ)
        have k : ∀ l, ⟪beside (κ := κ) (E c (step (r i l) (r i l))) (beside (p i) x), beside (E b X) (beside (E c (step (r i l) (r i l))) (beside (p i) x))⟫_ℂ = ⟪beside (p i) x, beside (E c (step (r i l) (r i l))) (beside (E b X) (beside (p i) x))⟫_ℂ := fun l => by
          rw [← swap b e, ← adjoint_inner_right, Ownsplit.ask_star hn, Ownsplit.ask_twice hn (unit i l)]
        rw [Finset.sum_congr rfl fun l _ => k l, ← inner_sum, parts_add (hE c) (all i)]
    · by_cases e : b = c
      · subst e; rw [Function.update_self]; exact unit x.1 x.2
      · rw [Function.update_of_ne e]; exact A.unit b ((Finset.mem_insert.mp hb).resolve_left e) x.1
    · simp only [split]
      by_cases e : b = c
      · subst e; rw [Function.update_self]; exact Ownsplit.ask_twice ((hE b).next (κ := κ)) (unit z.1 z.2) _
      · rw [Function.update_of_ne e, ← swap b (Ne.symm e), A.own b ((Finset.mem_insert.mp hb).resolve_left e) z.1]

section divide
/-- Four numbers in a row. -/
theorem chain (a b c p : ℂ) {x y z : ℝ} (h1 : ‖a - b‖ ≤ x) (h2 : ‖c - b‖ ≤ y) (h3 : ‖c - p‖ ≤ z) : ‖a - p‖ ≤ x + y + z := by
  have e : a - p = (a - b) - (c - b) + (c - p) := by ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)

variable {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {g : κ → W →L[ℂ] W} {N : κ → ℕ} {s : Finset κ} {Φ : Field κ W} {P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b} {h : ∀ b, Q b →L[ℂ] Q b} {a : ∀ b, κ → Q b →L[ℂ] Q b} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ} {T ε : ℝ}

/-- **All bodies in one time.** This is how the histories `χ j` belong to the state `Φ`.

* `waves`: each history has one classical wave.
* `follows`: up to the time `T`, everything in `W` goes in each history by the law with this classical wave. The error is at most `ε` in the mean square at all these times. (`Waves.obeys` says that it is at most `t ε`. That is more for short times, and nothing for long ones.)
* `has`: every body has a state `q j b` of its own in each of them.
* `shows`: for every quantity of a single body, the histories show together what `Φ` shows.
* `strong`: the mean amplitude of each wave in the histories is its mean strength in `Φ`.
* `light`: for each frequency `v`, the light acts as strongly on each body in the histories as in `Φ` (`intensity`). -/
structure Common (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (a : ∀ b, κ → Q b →L[ℂ] Q b) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ W) (T ε : ℝ) {J : Type} [Fintype J] (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → ∀ b, Q b) : Prop where
  waves : Waves f R U g N s T ε χ w ρ
  follows : ∀ t, 0 ≤ t → t ≤ T → ∀ m : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (m j) (drive g (fun k => -f k) s fun k => ρ j k * w j k)) → ∑ j, ‖U t (χ j) - law f (m j) t (χ j)‖ ^ 2 ≤ ε ^ 2
  has : ∀ b, Has (E b) χ fun j => q j b
  shows : ∀ t, 0 ≤ t → t ≤ T → ∀ b X, ‖∑ j, ⟪U t (χ j), beside (E b X) (U t (χ j))⟫_ℂ - ⟪Φ, beside (E b X) Φ⟫_ℂ‖ ≤ ε * ‖X‖
  strong : ∀ k ∈ s, |∑ j, ρ j k * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) Φ⟫_ℂ).re| ≤ ε
  light : ∀ b v, |∑ j, ‖χ j‖ ^ 2 * ‖force (a b) s f v (fun k => ρ j k * w j k) (q j b)‖ ^ 2 - intensity (E b) (a b) N s f v Φ| ≤ ε

omit [∀ b, CompleteSpace (Q b)] [∀ b, FiniteDimensional ℂ (Q b)] in
theorem Common.weaker {q : J → ∀ b, Q b} {ε' : ℝ} (C : Common f R U g E a N s Φ T ε' χ w ρ q) (e0 : 0 ≤ ε') (le : ε' ≤ ε) : Common f R U g E a N s Φ T ε χ w ρ q where
  waves := C.waves.weaker le_rfl e0 le
  follows t t0 tT m hm := (C.follows t t0 tT m hm).trans (pow_le_pow_left₀ e0 le 2)
  has := C.has
  shows t t0 tT b X := (C.shows t t0 tT b X).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))
  strong k hk := (C.strong k hk).trans le
  light b v := (C.light b v).trans le

omit [Countable κ] in
/-- The laws of everything and of each body in one classical wave. -/
theorem body_laws (B : Bodies E P h a R g s) (c : κ → ℂ) : ∃ (μ : ℝ → W ≃ₗᵢ[ℂ] W) (m : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b), Evolves R μ (drive g (fun k => -f k) s c) ∧ (∀ b, Evolves (P b) (m b) (drive (a b) (fun k => -f k) s c)) ∧ ∀ b, Free (E b) (m b) μ := by
  obtain ⟨μ, hμ⟩ := Lawstands.wave_law (f := f) B.cont g s c
  choose m hm using fun b => Lawstands.wave_law (f := f) (B.energy b).1 (a b) s c
  exact ⟨μ, m, hμ, hm, fun b => own_law (B.inside b) (B.free b) hμ (hm b) fun t X => (B.feels b).drive (B.inside b) _ c t X⟩

/-- **Every history can be divided until every body has a state of its own.** The numbers are those of `Owndivide.divided`. The assumptions `str` and `lit` are the last conclusions of `Howstrong.moving_strong`. -/
theorem divide [DecidableEq β] [Fintype β] (B : Bodies E P h a R g s) {G ε₁ ε₂ y η : ℝ} (T0 : 0 ≤ T) (e2 : 0 ≤ ε₂) (le2 : ε₂ ≤ ε₁) (hl : ε₂ + 2 * G * (G * (2 * ε₂)) ≤ ε) (y0 : 0 ≤ y) (hy : ε₁ ^ 2 + 2 * ε₁ ≤ y ^ 2) (n0 : 0 ≤ η) (hη : G * (2 * ε₁ + (ε₁ + y)) ≤ η) (he : η ≤ ε) (hs : 2 * T * η + 2 * T * ε₁ + ε₁ ≤ ε)
    (hU : Evolves (law f R) U fun _ => glow g N s) (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (aG : ∀ b, ∑ k ∈ s, ‖a b k‖ ≤ G) (M₂ : Moving f R U g N s Φ T ε₂ χ w ρ)
    (str : ∀ k ∈ s, |∑ j, ρ j k * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) Φ⟫_ℂ).re| ≤ ε₂) (lit : ∀ S ⊆ s, ∀ M : κ → W →L[ℂ] W, ∑ k ∈ S, ‖M k‖ ≤ G → |∑ j, ‖felt M N S (χ j)‖ ^ 2 - ‖felt M N S Φ‖ ^ 2| ≤ ε₂) :
    ∃ (I : Type) (_ : Fintype I) (χ' : J × I → Field κ W) (q : J × I → ∀ b, Q b), Common f R U g E a N s Φ T ε χ' (fun x => w x.1) (fun x => ρ x.1) q ∧ (∀ j, ∑ i, ‖χ' (j, i)‖ ^ 2 = ‖χ j‖ ^ 2) ∧ ∀ j, ∑ i, χ' (j, i) = χ j := by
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
  refine ⟨I, inferInstance, u, fun x => q x.1 x.2, ⟨⟨fun x k => M.phases x.1 k, fun x k => M.strengths x.1 k, uu, ?_, ?_, ?_⟩, fun t t0 tT m hm => (ob t t0 m hm).trans (pow_le_pow_left₀ (mul_nonneg t0 n0) (by linarith [num t t0 tT, mul_nonneg t0 n0]) 2), fun b => ⟨fun x => (A x.1).unit b (Finset.mem_univ b) x.2, fun x => (A x.1).own b (Finset.mem_univ b) x.2⟩, ?_, fun k hk => ?_, fun b v => ?_⟩, fun j => (A j).full (χ j), fun j => (A j).adds (χ j)⟩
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

end divide

#print axioms ask_all
#print axioms chain
#print axioms Common.weaker
#print axioms body_laws
#print axioms divide
end Askeach
