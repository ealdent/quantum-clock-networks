import Built
import Moved
import Ruler

/- Everything together. Given are the states of the universe, a set of questions without names, numbers or order, and a change of the universe that takes questions to questions. -/
namespace Arises
open Overlap Division Built

variable {F R J : Type*} [Field F] [AddCommGroup J] [Module F J]

/-- Questions that can be the readings of one clock. -/
structure Questions (E : R → J →ₗ[F] J) : Prop where
  twice : ∀ r, E r ∘ₗ E r = E r
  some : ∀ r, E r ≠ 0
  loops : Loops E
  linked : ∀ r r', Relation.ReflTransGen (Meet E) r r'

/-- `p r r'` is the chance that the question `r'` and then the question `r` are answered with yes after `r` was. -/
def Chance (co : ℝ → F) (E : R → J →ₗ[F] J) (p : R → R → ℝ) : Prop := ∀ r r', E r ∘ₗ E r' ∘ₗ E r = co (p r r') • E r

variable {E : R → J →ₗ[F] J} {V : J ≃ₗ[F] J} {φ : R → R}

/-- The change `V` takes the question `r` to the question `φ r`. -/
def Takes (E : R → J →ₗ[F] J) (V : J ≃ₗ[F] J) (φ : R → R) : Prop := ∀ r Ψ, V (E r Ψ) = E (φ r) (V Ψ)

/-- Chances do not change. -/
theorem same_chance {co : ℝ → F} (inj : Function.Injective co) {p : R → R → ℝ} (h : Chance co E p) (some : ∀ r, E r ≠ 0) (v : Takes E V φ) (r r' : R) : p (φ r) (φ r') = p r r' := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, E r Ψ ≠ 0 := by by_contra k; push_neg at k; exact some r (LinearMap.ext k)
  have a := congrArg V (LinearMap.congr_fun (h r r') Ψ)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul] at a
  rw [v, v, v] at a
  have b := LinearMap.congr_fun (h (φ r) (φ r')) (V Ψ)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at b
  rw [b] at a
  have ne : E (φ r) (V Ψ) ≠ 0 := by rw [← v]; exact fun e => hΨ (V.injective (by rw [e, map_zero]))
  exact inj (smul_left_injective F ne a)

/-- **A change of the universe that keeps the questions is a shift in time or a reflection.** -/
theorem shift {co : ℝ → F} (inj : Function.Injective co) {p : R → R → ℝ} (h : Chance co E p) (some : ∀ r, E r ≠ 0) (v : Takes E V φ) (onto : Function.Surjective φ) {m d : ℝ} {t : R → ℝ} (f : Ruler.Fits p m d t) :
    (∃ a, ∀ r, t (φ r) = t r + a) ∨ ∃ a, ∀ r, t (φ r) = a - t r := by
  have s := same_chance inj h some v
  have f' : Ruler.Fits p m d fun r => t (φ r) := ⟨f.onto.comp onto, f.pos, fun a b => by rw [← f.near, s], fun a b c e x y => by rw [← f.less _ _ _ _ (by rwa [s]) (by rwa [s]), s, s]⟩
  obtain ⟨a, k, -, e⟩ := Ruler.one_time f f'
  obtain ⟨r₀, h₀⟩ := f.onto 0
  obtain ⟨r₁, h₁⟩ := f.onto (d / 2)
  have d0 := f.pos
  have n : m < p r₁ r₀ := (f.near _ _).mpr (by rw [h₀, h₁, sub_zero, abs_of_pos (by linarith)]; linarith)
  have g := (Ruler.equal f (by rwa [s]) n).mp (s r₁ r₀)
  rw [e, e, h₀, h₁] at g
  have d' : |k| = 1 := by
    rw [show a + k * (d / 2) - (a + k * 0) = k * (d / 2) by ring, abs_mul, sub_zero] at g
    exact mul_right_cancel₀ (abs_pos.mpr (by linarith : d / 2 ≠ 0)).ne' (by rw [g, one_mul])
  rcases abs_eq (zero_le_one' ℝ) |>.mp d' with k1 | k1
  · exact .inl ⟨a, fun r => by rw [e, k1]; ring⟩
  · exact .inr ⟨a, fun r => by rw [e, k1]; ring⟩

/-- **Time and its law out of questions.** Let the questions be those of a clock, and let the changes `V x` of the universe follow one another like numbers and take questions to questions. Then
    there is a clock and a rest; there are maps `w x` of the rest that follow one another in the same way up to numbers; each change shifts all readings by the same time `a x`, with `a (x + y) = a x + a y`;
    and in every state of the universe that no `V x` changes, the rest goes from any reading `r` to the reading that is later by `a x` by the map `w x`. -/
theorem emerges (q : Questions E) {co : ℝ → F} (inj : Function.Injective co) {p : R → R → ℝ} (h : Chance co E p) {m d : ℝ} {t : R → ℝ} (f : Ruler.Fits p m d t)
    {V : ℝ → J ≃ₗ[F] J} {φ : ℝ → R → R} (v : ∀ x, Takes E (V x) (φ x)) (add : ∀ x y Ψ, V (x + y) Ψ = V x (V y Ψ)) (addφ : ∀ x y r, φ (x + y) r = φ x (φ y r)) (onto : ∀ x, Function.Surjective (φ x)) :
    ∃ (S : Submodule F J) (D : Dial F R J S) (w : ℝ → S ≃ₗ[F] S) (a : ℝ → ℝ), (∀ r, D.reads r = E r) ∧ (∀ x y, a (x + y) = a x + a y) ∧ (∀ x r, t (φ x r) = t r + a x) ∧
      (∀ x y, ∃ z : F, z ≠ 0 ∧ ∀ u, w (x + y) u = z • w x (w y u)) ∧
      ∀ x r, ∃ z : F, z ≠ 0 ∧ ∀ Ψ, (∀ x, V x Ψ = Ψ) → D.get (φ x r) Ψ = z • w x (D.get r Ψ) := by
  obtain ⟨r₀, h₀⟩ := f.onto 0
  haveI : Nonempty R := ⟨r₀⟩
  obtain ⟨D, hD⟩ := built q.loops q.twice q.some r₀ (q.linked r₀)
  have all : ∀ r r', D.Linked r r' := fun r r' => Relation.ReflTransGen.mono (fun _ _ o => meet_ov D hD o) (q.linked r r')
  have get_onto : ∀ r u, ∃ Ψ, D.get r Ψ = u := fun r u => ⟨D.put r ((D.ov r r)⁻¹ • u), by rw [D.meet, smul_smul, mul_inv_cancel₀ (D.real r), one_smul]⟩
  have vD : ∀ x, Moved.Moves D (V x) (φ x) := fun x r Ψ => by rw [hD, hD]; exact v x r Ψ
  obtain ⟨w, hw, hg⟩ := Moved.group vD add addφ get_onto all
  have sh : ∀ x, ∃ a, ∀ r, t (φ x r) = t r + a := fun x => by
    have two : ∀ r, φ x r = φ (x / 2) (φ (x / 2) r) := fun r => by rw [← addφ, add_halves]
    rcases shift inj h q.some (v (x / 2)) (onto _) f with ⟨a, k⟩ | ⟨a, k⟩
    · exact ⟨a + a, fun r => by rw [two, k, k]; ring⟩
    · exact ⟨0, fun r => by rw [two, k, k]; ring⟩
  choose a ha using sh
  refine ⟨_, D, w, a, hD, fun x y => ?_, ha, hg, fun x r => ?_⟩
  · have := ha (x + y) r₀
    rw [addφ, ha, ha] at this; linarith
  · obtain ⟨z, z0, k⟩ := hw x r
    exact ⟨z, z0, fun Ψ hΨ => by rw [← k, hΨ]⟩

#print axioms same_chance
#print axioms shift
#print axioms emerges
end Arises
