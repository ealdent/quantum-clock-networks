import Always
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice

/- The symmetries of a spacetime form a group `G`: moves in time, moves in space, turns and changes of speed. They need not commute. Let `G` act on the states of the universe by `V`, and let it move one yes/no
   question to the questions `E g`. A route through `G` is a list of steps. Each step follows one of the symmetries `γ i` for a while. -/
namespace Represent
open Carried Lawful Averaged Always
open scoped InnerProductSpace

variable {J S I G : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup S] [InnerProductSpace ℂ S] [Group G]

/-- One question, moved by a group. `w i` is the law of the rest along the symmetry `γ i`, made by the averaged energy as in `Averaged`. -/
structure Moved (E : G → J →ₗ[ℂ] J) (V : G →* (J ≃ₗᵢ[ℂ] J)) (c : S →ₗᵢ[ℂ] J) (γ : I → ℝ → G) (w : I → ℝ → (S ≃ₗᵢ[ℂ] S)) : Prop where
  shift : ∀ g g' x, V g (E g' x) = E (g * g') (V g x)
  yes : ∀ u, E 1 (c u) = c u
  onto : ∀ x, E 1 x = x → ∃ u, c u = x
  rule : ∀ i, Rule (fun t => E (γ i t)) Set.univ fun t => (V (γ i t)).toLinearIsometry.comp (c.comp (w i t)⁻¹.toLinearIsometry)

/-- Where a route ends, and what the laws along it do to the rest. -/
def place (γ : I → ℝ → G) (l : List (I × ℝ)) : G := (l.map fun p => γ p.1 p.2).prod
def law (w : I → ℝ → (S ≃ₗᵢ[ℂ] S)) (l : List (I × ℝ)) : S ≃ₗᵢ[ℂ] S := (l.map fun p => w p.1 p.2).prod

/-- The state `u` of the rest at the end of the route. -/
def same (V : G →* (J ≃ₗᵢ[ℂ] J)) (c : S →ₗᵢ[ℂ] J) (γ : I → ℝ → G) (w : I → ℝ → (S ≃ₗᵢ[ℂ] S)) (l : List (I × ℝ)) (u : S) : J := V (place γ l) (c ((law w l)⁻¹ u))

variable {E : G → J →ₗ[ℂ] J} {V : G →* (J ≃ₗᵢ[ℂ] J)} {c : S →ₗᵢ[ℂ] J} {γ : I → ℝ → G} {w : I → ℝ → (S ≃ₗᵢ[ℂ] S)}

theorem place_append (l l' : List (I × ℝ)) : place γ (l ++ l') = place γ l * place γ l' := by simp [place]
theorem law_append (l l' : List (I × ℝ)) : law w (l ++ l') = law w l * law w l' := by simp [law]

/-- **The comparison along a route is the one that the questions supply.** On each step it changes a state only as much as the question changes. -/
theorem leg (m : Moved E V c γ w) (l : List (I × ℝ)) (i : I) (u : S) : ∃ φ', Along (fun t => E (place γ l * γ i t)) (fun t => same V c γ w (l ++ [(i, t)]) u) φ' := by
  obtain ⟨φ', a⟩ := (m.rule i).rate ((law w l)⁻¹ u) (Set.mem_univ _)
  have e : ∀ t, same V c γ w (l ++ [(i, t)]) u = V (place γ l) (V (γ i t) (c ((w i t)⁻¹ ((law w l)⁻¹ u)))) := fun t => by
    unfold same
    rw [place_append, law_append, mul_inv_rev, map_mul]
    simp [place, law]
  refine ⟨fun t => V (place γ l) (φ' t), fun t => ?_, fun t => ?_, fun t => ?_⟩
  · have := m.shift (place γ l) (γ i t) (V (γ i t) (c ((w i t)⁻¹ ((law w l)⁻¹ u))))
    have b := a.on t
    simp only [LinearIsometry.coe_comp, Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry] at b
    rw [b] at this
    show E _ (same V c γ w (l ++ [(i, t)]) u) = same V c γ w (l ++ [(i, t)]) u
    rw [e, ← this]
  · have b := a.rate t
    have := ((V (place γ l)).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t b
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    exact e t
  · have := m.shift (place γ l) (γ i t) (φ' t)
    rw [a.none, map_zero] at this
    exact this.symm

/-- **When does the route not matter?** If and only if the rest itself carries the whole group: there is a representation `ρ` of `G` on the rest whose laws are the averaged energies. For the group of special relativity
    this says that the rest is a relativistic quantum system. -/
theorem carries (gen : ∀ g, ∃ l, place γ l = g) : (∀ l l', place γ l = place γ l' → ∀ u, same V c γ w l u = same V c γ w l' u) ↔ ∃ ρ : G →* (S ≃ₗᵢ[ℂ] S), ∀ i t, ρ (γ i t) = w i t := by
  constructor
  · intro a
    have b : ∀ l l', place γ l = place γ l' → law w l = law w l' := fun l l' e => by
      have : ∀ u, (law w l)⁻¹ u = (law w l')⁻¹ u := fun u => by
        have := a l l' e u
        unfold same at this
        rw [e] at this
        exact c.injective ((V (place γ l')).injective this)
      exact inv_injective (LinearIsometryEquiv.ext this)
    choose f hf using gen
    refine ⟨{ toFun := fun g => law w (f g), map_one' := ?_, map_mul' := fun g g' => ?_ }, fun i t => ?_⟩
    · have := b (f 1) [] (by rw [hf]; simp [place])
      rw [this]; simp [law]
    · rw [← law_append]; exact b _ _ (by rw [place_append, hf, hf, hf])
    · have := b (f (γ i t)) [(i, t)] (by rw [hf]; simp [place])
      show law w (f (γ i t)) = _
      rw [this]; simp [law]
  · rintro ⟨ρ, hρ⟩ l l' e u
    have : ∀ l, law w l = ρ (place γ l) := fun l => by
      unfold law place
      rw [map_list_prod, List.map_map]
      congr 1
      exact List.map_congr_left fun p _ => (hρ p.1 p.2).symm
    unfold same
    rw [this, this, e]

/-- **The same up to a number.** A number in front of the state of the rest has no meaning. Routes with the same end agree up to a number if and only if the rest carries the group up to numbers, as is usual in quantum
    mechanics. -/
theorem rays (gen : ∀ g, ∃ l, place γ l = g) : (∀ l l', place γ l = place γ l' → ∃ z : ℂ, ∀ u, same V c γ w l u = z • same V c γ w l' u) ↔
    ∃ ρ : G → (S ≃ₗᵢ[ℂ] S), ρ 1 = 1 ∧ (∀ g g', ∃ z : ℂ, ∀ u, ρ g (ρ g' u) = z • ρ (g * g') u) ∧ ∀ i t, ∃ z : ℂ, ∀ u, w i t u = z • ρ (γ i t) u := by
  classical
  constructor
  · intro a
    have b : ∀ l l', place γ l = place γ l' → ∃ z : ℂ, ∀ v, law w l v = z • law w l' v := fun l l' e => by
      obtain ⟨z, hz⟩ := a l' l e.symm
      refine ⟨z, fun v => ?_⟩
      have := hz (law w l v)
      unfold same at this
      rw [e, ← map_smul, ← map_smul] at this
      have := c.injective ((V (place γ l')).injective this)
      have i : (law w l)⁻¹ (law w l v) = v := (law w l).symm_apply_apply v
      rw [i] at this
      have := congrArg (law w l') this
      rw [map_smul] at this
      rw [← this]; exact ((law w l').apply_symm_apply _).symm
    choose f₀ hf₀ using gen
    let f := Function.update f₀ 1 []
    have f1 : f 1 = [] := Function.update_self _ _ _
    have hf : ∀ g, place γ (f g) = g := fun g => by
      by_cases h : g = 1
      · rw [h, f1]; simp [place]
      · rw [show f g = f₀ g from Function.update_of_ne h _ _, hf₀]
    refine ⟨fun g => law w (f g), by show law w (f 1) = 1; rw [f1]; simp [law], fun g g' => ?_, fun i t => ?_⟩
    · obtain ⟨z, hz⟩ := b (f g ++ f g') (f (g * g')) (by rw [place_append, hf, hf, hf])
      exact ⟨z, fun u => by rw [← hz, law_append]; rfl⟩
    · obtain ⟨z, hz⟩ := b [(i, t)] (f (γ i t)) (by rw [hf]; simp [place])
      exact ⟨z, fun u => by rw [← hz]; simp [law]⟩
  · rintro ⟨ρ, r1, mult, gener⟩ l l' e
    by_cases o : ∀ u : S, u = 0
    · exact ⟨0, fun u => by rw [o u]; simp [same]⟩
    push_neg at o
    obtain ⟨u₀, hu₀⟩ := o
    have key : ∀ l, ∃ z : ℂ, ∀ u, law w l u = z • ρ (place γ l) u := fun l => by
      induction l with
      | nil => exact ⟨1, fun u => by simp [law, place, r1]⟩
      | cons p l ih =>
        obtain ⟨z₁, h₁⟩ := ih
        obtain ⟨z₂, h₂⟩ := gener p.1 p.2
        obtain ⟨z₃, h₃⟩ := mult (γ p.1 p.2) (place γ l)
        refine ⟨z₂ * z₁ * z₃, fun u => ?_⟩
        have a : law w (p :: l) u = w p.1 p.2 (law w l u) := by simp [law]
        have b : place γ (p :: l) = γ p.1 p.2 * place γ l := by simp [place]
        rw [a, h₁, map_smul, h₂, h₃, b, smul_smul, smul_smul]; congr 1; ring
    obtain ⟨z, hz⟩ := key l
    obtain ⟨z', hz'⟩ := key l'
    have z0 : z ≠ 0 := fun h => hu₀ ((law w l).injective (by rw [hz, h, zero_smul, map_zero]))
    refine ⟨z' / z, fun u => ?_⟩
    have i : (law w l)⁻¹ u = (z' / z) • (law w l')⁻¹ u := (law w l).injective (by
      have a : law w l ((law w l)⁻¹ u) = u := (law w l).apply_symm_apply u
      have a' : law w l' ((law w l')⁻¹ u) = u := (law w l').apply_symm_apply u
      rw [a, map_smul, hz, smul_smul, div_mul_cancel₀ _ z0, e, ← hz', a'])
    unfold same
    rw [i, map_smul, map_smul, e]

/-- **Then the rest has one state at every place of the group, and the group acts on it.** In a state of the universe that no symmetry changes, the rest at `g` is in the state `ρ g u`. -/
theorem history (m : Moved E V c γ w) {ρ : G →* (S ≃ₗᵢ[ℂ] S)} (hρ : ∀ i t, ρ (γ i t) = w i t) {Ψ : J} (q : ∀ g, V g Ψ = Ψ) (twice : ∀ x, E 1 (E 1 x) = E 1 x) :
    ∃ u, ∀ l, E (place γ l) Ψ = same V c γ w l (ρ (place γ l) u) := by
  obtain ⟨u, hu⟩ := m.onto (E 1 Ψ) (twice Ψ)
  refine ⟨u, fun l => ?_⟩
  have := m.shift (place γ l) 1 Ψ
  rw [mul_one, q] at this
  have e : law w l = ρ (place γ l) := by
    unfold law place
    rw [map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ => (hρ p.1 p.2).symm
  unfold same
  rw [e, ← this, ← hu]
  congr 2
  exact ((ρ (place γ l)).symm_apply_apply u).symm

/-- **How far the averaged energies are from the pattern of the group.** The difference is made only of the parts of the changes that leave the question. -/
theorem defect {A : Type*} [Ring A] (e x y : A) (h : e * e = e) :
    e * (x * y - y * x) * e - (e * x * e * (e * y * e) - e * y * e * (e * x * e)) = e * x * (1 - e) * y * e - e * y * (1 - e) * x * e := by
  have a : ∀ x y : A, e * x * e * (e * y * e) = e * x * e * y * e := fun x y => by
    calc e * x * e * (e * y * e) = e * x * (e * e) * y * e := by noncomm_ring
      _ = _ := by rw [h]
  rw [a, a]; noncomm_ring

#print axioms leg
#print axioms carries
#print axioms rays
#print axioms history
#print axioms defect
end Represent
