import Askedlevels
import Askeach

/- **Several bodies with infinitely many levels are asked for a state of their own.** This is `Askeach.ask_all` for bodies whose levels need not be finite in number. For each body `b` a finite set `F b` of its levels is chosen. The body is asked for a state within these levels, in a basis in which its reduced state within them is diagonal, and it can also answer that it is outside these levels (`ask_levels`). In each part every body either has a state of its own within its levels, or it is outside them. The parts add up to the state. For the quantities of a single body they show together what the state shows, up to the part of the state in which this body is outside its levels (`Asked.shows`). What is lost are the products of a part within the levels and a part outside them.

`cut` is the part of `Askeach.divide` that needs no bodies. Every history of `Populated.Moving` is cut by questions that leave nothing out. The parts are again histories with one classical wave each, with the same phases and amplitudes. -/
namespace Askedbodies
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
open Manylevels Askedlevels

variable {κ : Type*} [Countable κ] {β : Type} {Q : β → Type*} [∀ b, NormedAddCommGroup (Q b)] [∀ b, InnerProductSpace ℂ (Q b)] [∀ b, CompleteSpace (Q b)] {ι : β → Type*} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The state `x` in parts, in which each body of `S` has a state of its own within its levels or is outside them.** The part `i` is `beside (p i) x`. If `inn i b` is true, the body `b` is in the state `q i b` in this part, and this state lies within the levels `F b`. If `inn i b` is false, the body `b` is outside the levels `F b` in this part.

* `full`, `adds`: the parts share out every state and add up to it.
* `com`: the questions do not disturb the bodies that were not asked.
* `outer`: the questions do not disturb the question whether a body is outside its levels.
* `same`: for the bodies that were not asked, the parts show together what `x` shows.
* `shows`: for a body that was asked, they do so up to twice the size of the quantity times the length of the part of `x` in which the body is outside its levels. -/
structure Asked (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (u : ∀ b, ι b → Q b) (F : ∀ b, Finset (ι b)) (S : Finset β) (x : Field κ W) {I : Type} [Fintype I] (p : I → W →L[ℂ] W) (q : I → ∀ b, Q b) (inn : I → β → Bool) : Prop where
  full : ∀ y : Field κ W, ∑ i, ‖beside (p i) y‖ ^ 2 = ‖y‖ ^ 2
  adds : ∀ y : Field κ W, ∑ i, beside (p i) y = y
  com : ∀ b, b ∉ S → ∀ X i (y : Field κ W), beside (p i) (beside (E b X) y) = beside (E b X) (beside (p i) y)
  outer : ∀ b i (y : Field κ W), beside (p i) (beside (E b (1 - within (u b) (F b))) y) = beside (E b (1 - within (u b) (F b))) (beside (p i) y)
  same : ∀ b, b ∉ S → ∀ X, ∑ i, ⟪beside (p i) x, beside (E b X) (beside (p i) x)⟫_ℂ = ⟪x, beside (E b X) x⟫_ℂ
  shows : ∀ b ∈ S, ∀ X, ‖∑ i, ⟪beside (p i) x, beside (E b X) (beside (p i) x)⟫_ℂ - ⟪x, beside (E b X) x⟫_ℂ‖ ≤ 2 * ‖X‖ * (‖beside (κ := κ) (E b (1 - within (u b) (F b))) x‖ * ‖x‖)
  own : ∀ b ∈ S, ∀ i, inn i b = true → ‖q i b‖ = 1 ∧ beside (E b (step (q i b) (q i b))) (beside (p i) x) = beside (p i) x ∧ within (u b) (F b) (q i b) = q i b
  out : ∀ b ∈ S, ∀ i, inn i b = false → beside (E b (1 - within (u b) (F b))) (beside (p i) x) = beside (p i) x

variable {E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)} {u : ∀ b, ι b → Q b}

/-- **All bodies can be asked, one after the other**, each for a state within finitely many of its levels or for being outside them. -/
theorem ask_levels [DecidableEq β] (hu : ∀ b, Orthonormal ℂ (u b)) (hE : ∀ b, Inside (E b)) (apart : ∀ b b', b ≠ b' → ∀ X Y, E b X * E b' Y = E b' Y * E b X) (F : ∀ b, Finset (ι b)) (S : Finset β) :
    ∃ (I : Type) (_ : Fintype I), ∀ x : Field κ W, ∃ (p : I → W →L[ℂ] W) (q : I → ∀ b, Q b) (inn : I → β → Bool), Asked E u F S x p q inn := by
  induction S using Finset.induction_on with
  | empty =>
    have one : ∀ y : Field κ W, beside (κ := κ) (1 : W →L[ℂ] W) y = y := fun y => by rw [Uneventful.beside_one, ContinuousLinearMap.one_apply]
    exact ⟨Unit, inferInstance, fun x => ⟨fun _ => 1, fun _ _ => 0, fun _ _ => false, ⟨fun y => by simp [one], fun y => by simp [one], fun b _ X i y => by simp [one], fun b i y => by simp [one], fun b _ X => by simp [one], fun b hb => absurd hb (Finset.notMem_empty b), fun b hb => absurd hb (Finset.notMem_empty b), fun b hb => absurd hb (Finset.notMem_empty b)⟩⟩⟩
  | insert c S hc ih =>
    obtain ⟨I, _, ih⟩ := ih
    refine ⟨I × Option (Fin (Module.finrank ℂ (room (u c) (F c)))), inferInstance, fun x => ?_⟩
    obtain ⟨p, q, inn, A⟩ := ih x
    have hF := (hE c).next (κ := κ)
    choose r unit inS quest show_ using fun i => asks (hu c) hF (F c) (beside (p i) x)
    have split : ∀ i o (y : Field κ W), beside (κ := κ) (E c (ask (u c) (F c) (r i) o) * p i) y = beside (E c (ask (u c) (F c) (r i) o)) (beside (p i) y) := fun i o y => by rw [beside_mul, ContinuousLinearMap.mul_apply]
    have swap : ∀ b, c ≠ b → ∀ X Y (y : Field κ W), beside (κ := κ) (E c X) (beside (E b Y) y) = beside (E b Y) (beside (E c X) y) := fun b ne X Y y => by
      rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, ← beside_mul, ← beside_mul, apart c b ne]
    -- what the questions to `c` do not disturb is shown by the answers together
    have keep : ∀ b, c ≠ b → ∀ X i, ∑ o, ⟪beside (κ := κ) (E c (ask (u c) (F c) (r i) o)) (beside (p i) x), beside (E b X) (beside (E c (ask (u c) (F c) (r i) o)) (beside (p i) x))⟫_ℂ = ⟪beside (p i) x, beside (E b X) (beside (p i) x)⟫_ℂ :=
      fun b ne X i => proj_keeps hF (quest i) (fun o y => swap b ne _ _ y) _
    refine ⟨fun z => E c (ask (u c) (F c) (r z.1) z.2) * p z.1, fun z => Function.update (q z.1) c (Option.elim z.2 0 (r z.1)), fun z => Function.update (inn z.1) c z.2.isSome, ⟨fun y => ?_, fun y => ?_, fun b hb X z y => ?_, fun b z y => ?_, fun b hb X => ?_, fun b hb X => ?_, fun b hb z hz => ?_, fun b hb z hz => ?_⟩⟩
    · rw [Fintype.sum_prod_type, ← A.full y]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [split]
      exact proj_full hF (quest i) _
    · rw [Fintype.sum_prod_type]
      conv_rhs => rw [← A.adds y]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [split]
      exact proj_adds hF (quest i) _
    · have bc : c ≠ b := fun h => hb (h ▸ Finset.mem_insert_self c S)
      have bS : b ∉ S := fun h => hb (Finset.mem_insert_of_mem h)
      simp only [split]
      rw [A.com b bS, swap b bc]
    · simp only [split]
      by_cases e : c = b
      · subst e
        have co : ∀ v : Field κ W, beside (κ := κ) (E c (ask (u c) (F c) (r z.1) z.2)) (beside (E c (1 - within (u c) (F c))) v) = beside (E c (1 - within (u c) (F c))) (beside (E c (ask (u c) (F c) (r z.1) z.2)) v) := fun v => by
          rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, ← beside_mul, ← beside_mul, ← (hE c).mul, ← (hE c).mul, ask_outer (F c) (inS z.1) z.2]
        rw [A.outer c, co]
      · rw [A.outer b, swap b e]
    · have bc : c ≠ b := fun h => hb (h ▸ Finset.mem_insert_self c S)
      have bS : b ∉ S := fun h => hb (Finset.mem_insert_of_mem h)
      rw [Fintype.sum_prod_type]
      simp only [split, keep b bc]
      exact A.same b bS X
    · by_cases e : c = b
      · subst e
        have key : ∀ i, ‖∑ o, ⟪beside (κ := κ) (E c (ask (u c) (F c) (r i) o)) (beside (p i) x), beside (E c X) (beside (E c (ask (u c) (F c) (r i) o)) (beside (p i) x))⟫_ℂ - ⟪beside (p i) x, beside (E c X) (beside (p i) x)⟫_ℂ‖ ≤ 2 * ‖X‖ * (‖beside (κ := κ) (E c (1 - within (u c) (F c))) (beside (p i) x)‖ * ‖beside (p i) x‖) := fun i => show_ i X
        have e1 : ∑ i, ‖beside (κ := κ) (E c (1 - within (u c) (F c))) (beside (p i) x)‖ ^ 2 = ‖beside (κ := κ) (E c (1 - within (u c) (F c))) x‖ ^ 2 := by
          rw [← A.full (beside (κ := κ) (E c (1 - within (u c) (F c))) x)]
          exact Finset.sum_congr rfl fun i _ => by rw [A.outer c]
        rw [Fintype.sum_prod_type, ← A.same c hc X, ← Finset.sum_sub_distrib]
        simp only [split]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => key i).trans ?_)
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
        rw [e1, A.full x, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      · have bS : b ∈ S := (Finset.mem_insert.mp hb).resolve_left (Ne.symm e)
        rw [Fintype.sum_prod_type]
        simp only [split, keep b e]
        exact A.shows b bS X
    · obtain ⟨i, o⟩ := z
      simp only [split]
      by_cases e : b = c
      · subst e
        rw [Function.update_self] at hz ⊢
        cases o with
        | none => simp at hz
        | some l =>
          refine ⟨unit i l, ?_, inS i l⟩
          exact Ownsplit.ask_twice ((hE b).next (κ := κ)) (unit i l) _
      · rw [Function.update_of_ne e] at hz ⊢
        obtain ⟨h1, h2, h3⟩ := A.own b ((Finset.mem_insert.mp hb).resolve_left e) i hz
        exact ⟨h1, by rw [← swap b (Ne.symm e), h2], h3⟩
    · obtain ⟨i, o⟩ := z
      simp only [split]
      by_cases e : b = c
      · subst e
        rw [Function.update_self] at hz
        cases o with
        | some l => simp at hz
        | none =>
          show beside (E b (1 - within (u b) (F b))) (beside (E b (1 - within (u b) (F b))) (beside (p i) x)) = beside (E b (1 - within (u b) (F b))) (beside (p i) x)
          rw [← ContinuousLinearMap.mul_apply, ← beside_mul, ← (hE b).mul, outer_twice (hu b)]
      · rw [Function.update_of_ne e] at hz
        rw [← swap b (Ne.symm e), A.out b ((Finset.mem_insert.mp hb).resolve_left e) i hz]

section cut
variable {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {g : κ → W →L[ℂ] W} {N : κ → ℕ} {s : Finset κ} {Φ : Field κ W} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ} {T ε : ℝ}

/-- **Histories that are cut by questions are histories again.** Each history `χ j` of `Populated.Moving` is cut into the parts `beside (p j i) (χ j)`, and the questions `p j` leave nothing out. Then the parts are histories with one classical wave each (`Eachbody.Waves`), with the phases and amplitudes of the history they come from. Up to the time `T`, everything goes in each part by the law with this classical wave, up to `ε` in the mean square. The numbers are those of `Askeach.divide`. Nothing is asked of the bodies here. -/
theorem cut {I : Type} [Fintype I] (cont : ∀ v, Continuous fun t => R t v) {G ε₁ ε₂ y η : ℝ} (T0 : 0 ≤ T) (e2 : 0 ≤ ε₂) (le2 : ε₂ ≤ ε₁) (y0 : 0 ≤ y) (hy : ε₁ ^ 2 + 2 * ε₁ ≤ y ^ 2) (n0 : 0 ≤ η) (hη : G * (2 * ε₁ + (ε₁ + y)) ≤ η) (he : η ≤ ε) (hs : 2 * T * η + 2 * T * ε₁ + ε₁ ≤ ε)
    (hU : Evolves (law f R) U fun _ => glow g N s) (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (M₂ : Moving f R U g N s Φ T ε₂ χ w ρ) (p : J → I → W →L[ℂ] W) (full : ∀ j (y : Field κ W), ∑ i, ‖beside (p j i) y‖ ^ 2 = ‖y‖ ^ 2) :
    Waves f R U g N s T ε (fun x : J × I => beside (p x.1 x.2) (χ x.1)) (fun x => w x.1) (fun x => ρ x.1) ∧
    ∀ t, 0 ≤ t → t ≤ T → ∀ m : J × I → ℝ → W ≃ₗᵢ[ℂ] W, (∀ x : J × I, Evolves R (m x) (drive g (fun k => -f k) s fun k => (ρ x.1 k : ℂ) * w x.1 k)) → ∑ x : J × I, ‖U t (beside (p x.1 x.2) (χ x.1)) - law f (m x) t (beside (p x.1 x.2) (χ x.1))‖ ^ 2 ≤ ε ^ 2 := by
  have e1 : 0 ≤ ε₁ := e2.trans le2
  have M : Moving f R U g N s Φ T ε₁ χ w ρ := Restless.less M₂ e2 le2
  set u : J × I → Field κ W := fun x => beside (p x.1 x.2) (χ x.1) with hu
  have ρ1 : ∀ j k, |ρ j k| ≤ 1 := fun j k => abs_le.mpr ⟨by linarith [(M.strengths j k).1], (M.strengths j k).2⟩
  have hS := Truelight.true_strong (f := f) (R := R) g N s (η := ∑ k ∈ s, √(1 / (N k : ℝ))) (fun k hk => Finset.single_le_sum (f := fun k => √(1 / (N k : ℝ))) (fun _ _ => Real.sqrt_nonneg _) hk) hU
  have ful : ∀ k, hand (W := W) k * adjoint (hand (W := W) k) = 1 := hS.full
  have small : ∀ k, ‖hand (κ := κ) (W := W) k‖ ≤ 1 := hS.small
  -- the errors of the parts add up to the error of the history
  have err : ∀ (C : Field κ W →L[ℂ] Field κ W), (∀ (B : W →L[ℂ] W) y, C (beside B y) = beside B (C y)) → ∀ (c : J → ℂ) (e : ℝ), ∑ j, ‖C (χ j) - c j • χ j‖ ^ 2 ≤ e → ∑ x, ‖C (u x) - c x.1 • u x‖ ^ 2 ≤ e := fun C com c e h => by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans_le h
    rw [← full j (C (χ j) - c j • χ j)]
    exact Finset.sum_congr rfl fun i _ => by rw [com, ← map_smul, ← map_sub]
  have zh : ∀ k ∈ s, ∑ j, ‖hand k (χ j) - w j k • χ j‖ ^ 2 ≤ ε₁ ^ 2 := fun k hk => by
    have := M.goes 0 le_rfl T0 k hk
    simpa only [hU.start, hand_after] using this
  have zd : ∀ k ∈ s, ∑ j, ‖dim k (N k) (χ j) - (ρ j k : ℂ) • χ j‖ ^ 2 ≤ ε₁ ^ 2 := fun k hk => by
    have := M.keeps 0 le_rfl T0 k hk
    simpa only [hU.start, dim_after] using this
  have zp : ∀ k ∈ s, ∑ j, ‖adjoint (hand (W := W) k) (χ j) - conj (w j k) • χ j‖ ^ 2 ≤ y ^ 2 := fun k hk =>
    (back_sum (ful k) (small k) χ M.chances (fun j => M.phases j k) e1 (zh k hk)).trans hy
  have uh : ∀ k ∈ s, ∑ x, ‖hand k (u x) - w x.1 k • u x‖ ^ 2 ≤ ε₁ ^ 2 := fun k hk => err _ (fun B y => hand_beside B k y) (fun j => w j k) _ (zh k hk)
  have ud : ∀ k ∈ s, ∑ x, ‖dim k (N k) (u x) - (ρ x.1 k : ℂ) • u x‖ ^ 2 ≤ ε₁ ^ 2 := fun k hk => err _ (fun B y => dim_beside B k (N k) y) (fun j => (ρ j k : ℂ)) _ (zd k hk)
  have up : ∀ k ∈ s, ∑ x, ‖adjoint (hand (W := W) k) (u x) - conj (w x.1 k) • u x‖ ^ 2 ≤ y ^ 2 := fun k hk => err _ (fun B y => put_beside B k y) (fun j => conj (w j k)) _ (zp k hk)
  have uu : ∑ x, ‖u x‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_congr rfl fun j _ => full j (χ j)).trans M.chances
  have ob : ∀ t, 0 ≤ t → ∀ m : J × I → ℝ → W ≃ₗᵢ[ℂ] W, (∀ x : J × I, Evolves R (m x) (drive g (fun k => -f k) s fun k => (ρ x.1 k : ℂ) * w x.1 k)) → ∑ x, ‖U t (u x) - law f (m x) t (u x)‖ ^ 2 ≤ (t * η) ^ 2 := fun t t0 m hm =>
    obeys_all g N s hU u (ρ := fun x => ρ x.1) (fun x k => ρ1 x.1 k) (w := fun x => w x.1) (fun x k => M.phases x.1 k) e1 y0 ud uh up hG hη t0 m hm
  obtain ⟨μ, hμ⟩ := Lawstands.wave_laws (f := f) cont g s fun j k => (ρ j k : ℂ) * w j k
  have obμ : ∀ t, 0 ≤ t → ∑ x, ‖U t (u x) - law f (μ x.1) t (u x)‖ ^ 2 ≤ (t * η) ^ 2 := fun t t0 => ob t t0 (fun x => μ x.1) fun x => hμ x.1
  have num : ∀ t, 0 ≤ t → t ≤ T → t * η + ε₁ + t * η ≤ ε := fun t t0 tT => by
    nlinarith [mul_le_mul_of_nonneg_right tT n0, mul_nonneg T0 e1]
  refine ⟨⟨fun x k => M.phases x.1 k, fun x k => M.strengths x.1 k, uu, ?_, ?_, ?_⟩, fun t t0 tT m hm => (ob t t0 m hm).trans (pow_le_pow_left₀ (mul_nonneg t0 n0) (by linarith [num t t0 tT, mul_nonneg t0 n0]) 2)⟩
  · intro t t0 tT k hk
    have st := stays_sharp (V := Field κ W) (C := hand (W := W) k) (fun v => Truecounts.hand_small k v) (c := fun x : J × I => w x.1 k * turn (-f k * t)) (fun x => le_of_eq (by rw [norm_mul, M.phases, turn_norm, mul_one])) (fun x => U t (u x)) (fun x => law f (μ x.1) t (u x)) (mul_nonneg t0 n0) e1 (obμ t t0) (by simpa only [hand_after] using uh k hk)
    exact st.trans (pow_le_pow_left₀ (by positivity) (num t t0 tT) 2)
  · intro t t0 tT k hk
    have st := stays_sharp (V := Field κ W) (C := dim (W := W) k (N k)) (fun v => Truecounts.dim_small k (N k) v) (c := fun x : J × I => (ρ x.1 k : ℂ)) (fun x => by rw [Complex.norm_real]; exact ρ1 x.1 k) (fun x => U t (u x)) (fun x => law f (μ x.1) t (u x)) (mul_nonneg t0 n0) e1 (obμ t t0) (by simpa only [dim_after] using ud k hk)
    exact st.trans (pow_le_pow_left₀ (by positivity) (num t t0 tT) 2)
  · intro t t0 tT m hm
    exact (ob t t0 m hm).trans (pow_le_pow_left₀ (mul_nonneg t0 n0) (mul_le_mul_of_nonneg_left he t0) 2)

end cut

#print axioms ask_levels
#print axioms cut
end Askedbodies
