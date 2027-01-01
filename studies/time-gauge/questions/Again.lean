import Arises
import Mathlib.Algebra.Module.Equiv.Basic

/- One question is enough. The other questions are the same question, asked after the universe has been changed. -/
namespace Again
open Overlap Division Built

variable {F G J : Type*} [Field F] [Group G] [AddCommGroup J] [Module F J]

/-- The question `E` after the change `V g`. -/
def later (V : G →* (J ≃ₗ[F] J)) (E : J →ₗ[F] J) (g : G) : J →ₗ[F] J := (V g).toLinearMap ∘ₗ E ∘ₗ (V g⁻¹).toLinearMap

/-- **The test for a clock.** Ask `E`, change the universe by `V g`, ask `E` again. If the answer is yes both times, the state has changed by the map `W g`, with the amplitude `a g`. The maps `W g` follow one
    another as the changes do, up to numbers. The amplitude must be the same for all states. -/
structure Test (V : G →* (J ≃ₗ[F] J)) (E : J →ₗ[F] J) (a : G → F) (W : G → J →ₗ[F] J) : Prop where
  twice : E ∘ₗ E = E
  again : ∀ g Ψ, E (V g (E Ψ)) = a g • W g (E Ψ)
  stays : ∀ g Ψ, E (W g (E Ψ)) = W g (E Ψ)
  follow : ∀ g h, ∃ z : F, ∀ Ψ, W g (W h (E Ψ)) = z • W (g * h) (E Ψ)
  start : ∃ z : F, ∀ Ψ, W 1 (E Ψ) = z • E Ψ

variable {V : G →* (J ≃ₗ[F] J)} {E : J →ₗ[F] J} {a : G → F} {W : G → J →ₗ[F] J}

theorem VV (g h : G) (Ψ : J) : V g (V h Ψ) = V (g * h) Ψ := by rw [map_mul]; rfl

theorem later_apply (g : G) (Ψ : J) : later V E g Ψ = V g (E (V g⁻¹ Ψ)) := rfl

theorem V1 (Ψ : J) : V 1 Ψ = Ψ := by rw [map_one]; rfl

theorem later_twice (t : E ∘ₗ E = E) (g : G) : later V E g ∘ₗ later V E g = later V E g := by
  ext Ψ
  have T : ∀ Ψ, E (E Ψ) = E Ψ := LinearMap.congr_fun t
  rw [LinearMap.comp_apply, later_apply, later_apply, VV, inv_mul_cancel, V1, T]

theorem later_ne (ne : E ≠ 0) (g : G) : later V E g ≠ 0 := fun e => ne (by
  ext Ψ
  have := LinearMap.congr_fun e (V g Ψ)
  rw [later_apply, VV, inv_mul_cancel, V1, LinearMap.zero_apply] at this
  rw [LinearMap.zero_apply]
  exact (V g).injective (by rw [map_zero]; exact this))

/-- The changes take questions to questions. -/
theorem takes (g h : G) (Ψ : J) : V g (later V E h Ψ) = later V E (g * h) (V g Ψ) := by
  rw [later_apply, later_apply, VV, VV, mul_inv_rev, inv_mul_cancel_right]

/-- **One question that passes the test gives the questions of a clock.** -/
theorem loops (T : Test V E a W) : Loops (later V E) := by
  choose z hz using T.follow
  obtain ⟨y, hy⟩ := T.start
  have key : ∀ (g k h : G) Ψ, later V E k (V h (W (h⁻¹ * g) (E Ψ))) = (a (k⁻¹ * h) * z (k⁻¹ * h) (h⁻¹ * g)) • V k (W (k⁻¹ * g) (E Ψ)) := fun g k h Ψ => by
    simp only [later, LinearMap.comp_apply, LinearEquiv.coe_coe, VV]
    rw [← T.stays, T.again, T.stays, hz, map_smul, map_smul, smul_smul, mul_assoc, mul_inv_cancel_left]
  have row : ∀ X, Row (later V E) X → ∀ g, ∃ (c : F) (h : G), ∀ Ψ, X (V g (W 1 (E Ψ))) = c • V h (W (h⁻¹ * g) (E Ψ)) := by
    intro X x g
    induction x with
    | none => exact ⟨1, g, fun Ψ => by simp⟩
    | next k _ ih =>
      obtain ⟨c, h, e⟩ := ih
      exact ⟨c * (a (k⁻¹ * h) * z (k⁻¹ * h) (h⁻¹ * g)), k, fun Ψ => by rw [LinearMap.comp_apply, e, map_smul, key, smul_smul]⟩
  intro g X x
  by_cases y0 : y = 0
  · refine ⟨0, LinearMap.ext fun Ψ => ?_⟩
    have W1 : ∀ Ψ, W 1 (E Ψ) = 0 := fun Ψ => by rw [hy, y0, zero_smul]
    have E0 : ∀ Ψ, E Ψ = 0 := fun Ψ => by
      have := T.again 1 Ψ
      rw [W1, smul_zero, map_one] at this
      have t : E (E Ψ) = E Ψ := LinearMap.congr_fun T.twice Ψ
      rw [← t]; exact this
    simp [later, E0]
  · obtain ⟨c, h, e⟩ := row X x g
    refine ⟨y⁻¹ * (c * (a (g⁻¹ * h) * z (g⁻¹ * h) (h⁻¹ * g)) * y), LinearMap.ext fun Ψ => ?_⟩
    have k := congrArg (later V E g) (e (V g⁻¹ Ψ))
    rw [hy, map_smul, map_smul, map_smul, map_smul, key, inv_mul_cancel, hy, map_smul] at k
    have k' := congrArg (y⁻¹ • ·) k
    simp only [smul_smul, inv_mul_cancel₀ y0, one_smul] at k'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, later_apply g Ψ, k']
    congr 1; ring

/-- The converse. If the question belongs to a clock with linked readings and the changes take readings to readings, the question passes the test. -/
theorem test {S : Type*} [AddCommGroup S] [Module F S] (D : Dial F G J S) (h : ∀ g, D.reads g = later V E g) (t : E ∘ₗ E = E) (all : ∀ r r', D.Linked r r') : ∃ a W, Test V E a W := by
  have E1 : ∀ Ψ, D.put 1 (D.get 1 Ψ) = E Ψ := fun Ψ => by have := LinearMap.congr_fun (h 1) Ψ; rw [later_apply, inv_one, V1, V1] at this; exact this
  have T : ∀ Ψ, E (E Ψ) = E Ψ := LinearMap.congr_fun t
  have onto : ∀ r u, ∃ Ψ, D.get r Ψ = u := fun r u => ⟨D.put r ((D.ov r r)⁻¹ • u), by rw [D.meet, smul_smul, mul_inv_cancel₀ (D.real r), one_smul]⟩
  have mv : ∀ g, Moved.Moves D (V g) (g * ·) := fun g r Ψ => by rw [h, h]; exact takes g r Ψ
  obtain ⟨w, hw, hg⟩ := Moved.group (T := Additive G) (V := fun g => V g.toMul) (φ := fun g r => g.toMul * r) (fun g => mv g.toMul) (fun g k Ψ => (VV _ _ Ψ).symm) (fun g k r => mul_assoc _ _ _) onto all
  choose z z0 hz using hw
  choose y y0 hy using hg
  have o := D.real 1
  let W : G → J →ₗ[F] J := fun g => D.put 1 ∘ₗ (w (.ofMul g)).toLinearMap ∘ₗ D.get 1
  have hW : ∀ g Ψ, W g Ψ = D.put 1 (w (.ofMul g) (D.get 1 Ψ)) := fun g Ψ => rfl
  refine ⟨fun g => z (.ofMul g) g⁻¹ * D.ov g⁻¹ 1 * (D.ov 1 1)⁻¹, W, t, fun g Ψ => ?_, fun g Ψ => ?_, fun g k => ⟨D.ov 1 1 * (y (.ofMul g) (.ofMul k))⁻¹, fun Ψ => ?_⟩, ⟨(y 0 0)⁻¹, fun Ψ => ?_⟩⟩
  · have a := hz (.ofMul g) g⁻¹ (E Ψ)
    simp only [toMul_ofMul, mul_inv_cancel] at a
    rw [← E1 (V g (E Ψ)), a, hW, ← E1 Ψ, D.meet, D.meet, map_smul, map_smul, map_smul, map_smul, map_smul, smul_smul, smul_smul, mul_assoc _ _ (D.ov 1 1), inv_mul_cancel₀ o, mul_one]
  · obtain ⟨Φ, hΦ⟩ := onto 1 (w (.ofMul g) (D.get 1 (E Ψ)))
    rw [hW, ← hΦ, E1, T]
  · rw [hW, hW, hW, D.meet, map_smul, map_smul, ofMul_mul, hy, map_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (y0 _ _), mul_one]
  · have a := hy 0 0 (D.get 1 (E Ψ))
    rw [add_zero] at a
    have b := (w 0).injective (show w 0 (D.get 1 (E Ψ)) = w 0 (y 0 0 • w 0 (D.get 1 (E Ψ))) by rw [map_smul]; exact a)
    have c : w 0 (D.get 1 (E Ψ)) = (y 0 0)⁻¹ • D.get 1 (E Ψ) := by
      conv_rhs => rw [b]
      rw [smul_smul, inv_mul_cancel₀ (y0 _ _), one_smul]
    rw [hW, ofMul_one, c, map_smul, E1, T]

/-- **Time out of one question.** Let the changes `V x` follow one another like numbers. Let the question `E` pass the test, let the chance of a second yes be `f` of the change in between, and let `f` fall at
    first as in `Ruler.clocks`. Then there is a clock and a rest, `x` is the time that the clock shows up to its zero, unit and direction, every `V x` acts on the clock and on the rest separately, and in every state of the universe that
    does not change, the rest goes from the time `s` to the time `s + x` by the map `w x`. -/
theorem time {V : Multiplicative ℝ →* (J ≃ₗ[F] J)} {a : Multiplicative ℝ → F} {W : Multiplicative ℝ → J →ₗ[F] J} (T : Test V E a W) (ne : E ≠ 0) {co : ℝ → F} (inj : Function.Injective co) (co0 : co 0 = 0) {f : ℝ → ℝ}
    (chance : Arises.Chance co (fun r : ℝ => later V E (.ofAdd r)) fun r r' => f (r - r')) (pos : ∃ b > 0, ∀ x, |x| < b → f x ≠ 0) {m d : ℝ} (fit : Ruler.Fits (fun r r' => f (r - r')) m d fun r => r) :
    ∃ (S : Submodule F J) (D : Dial F ℝ J S) (w : ℝ → S ≃ₗ[F] S), (∀ r, D.reads r = later V E (.ofAdd r)) ∧ (∀ x y, ∃ z : F, z ≠ 0 ∧ ∀ u, w (x + y) u = z • w x (w y u)) ∧
      (∀ x s, ∃ z : F, z ≠ 0 ∧ (∀ Ψ, D.get (s + x) (V (.ofAdd x) Ψ) = z • w x (D.get s Ψ)) ∧ ∀ Ψ, (∀ x, V x Ψ = Ψ) → D.get (s + x) Ψ = z • w x (D.get s Ψ)) ∧
      ∀ (d' : ℝ) (t : ℝ → ℝ), Ruler.Fits (fun r r' => f (r - r')) m d' t → ∃ b k : ℝ, k ≠ 0 ∧ ∀ r, t r = b + k * r := by
  let E' : ℝ → J →ₗ[F] J := fun r => later V E (.ofAdd r)
  have co_ne : ∀ {x}, x ≠ 0 → co x ≠ 0 := fun h e => h (inj (by rw [e, co0]))
  have some : ∀ r, E' r ≠ 0 := fun r => later_ne ne _
  obtain ⟨b, b0, hb⟩ := pos
  have meet : ∀ r r', |r - r'| < b → Meet E' r r' := fun r r' l => by
    unfold Meet; rw [chance r r']; exact smul_ne_zero (co_ne (hb _ l)) (some r)
  have linked : ∀ r r', Relation.ReflTransGen (Meet E') r r' := fun r r' => by
    obtain ⟨n, hn⟩ := exists_nat_gt (|r' - r| / b)
    have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    have go : ∀ k : ℕ, Relation.ReflTransGen (Meet E') r (r + k * ((r' - r) / n)) := fun k => by
      induction k with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ k ih =>
        refine ih.tail (meet _ _ ?_)
        rw [show r + k * ((r' - r) / n) - (r + ((k + 1 : ℕ) : ℝ) * ((r' - r) / n)) = -((r' - r) / n) by push_cast; ring, abs_neg, abs_div, abs_of_pos n0, div_lt_iff₀ n0]
        rwa [div_lt_iff₀ b0, mul_comm] at hn
    have := go n
    rwa [mul_div_cancel₀ _ n0.ne', add_sub_cancel] at this
  have lp : Loops E' := fun r X x => by
    have : Row (later V E) X := by
      induction x with
      | none => exact .none
      | next r _ ih => exact .next _ ih
    exact loops T _ X this
  obtain ⟨D, hD⟩ := built lp (fun r => later_twice T.twice _) some 0 (linked 0)
  have all : ∀ r r', D.Linked r r' := fun r r' => Relation.ReflTransGen.mono (fun _ _ o => meet_ov D hD o) (linked r r')
  have onto : ∀ r u, ∃ Ψ, D.get r Ψ = u := fun r u => ⟨D.put r ((D.ov r r)⁻¹ • u), by rw [D.meet, smul_smul, mul_inv_cancel₀ (D.real r), one_smul]⟩
  have mv : ∀ x : ℝ, Moved.Moves D (V (.ofAdd x)) (· + x) := fun x r Ψ => by
    rw [hD, hD]; have := takes (V := V) (E := E) (.ofAdd x) (.ofAdd r) Ψ; rwa [← ofAdd_add, add_comm] at this
  obtain ⟨w, hw, hg⟩ := Moved.group (V := fun x : ℝ => V (.ofAdd x)) (φ := fun x r => r + x) mv (fun x y Ψ => (VV _ _ Ψ).symm) (fun x y r => by ring) onto all
  refine ⟨_, D, w, hD, hg, fun x s => ?_, fun d' t h => Ruler.one_time fit h⟩
  obtain ⟨z, z0, k⟩ := hw x s
  exact ⟨z, z0, k, fun Ψ hΨ => by rw [← k, hΨ]⟩

#print axioms loops
#print axioms test
#print axioms time
end Again
