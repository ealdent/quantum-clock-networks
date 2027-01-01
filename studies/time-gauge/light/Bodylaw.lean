import Ownstate

/- **A body that acts on nothing but the light has a law of its own in a classical wave.** The body `Q` is a part of something larger, `W`. The larger thing can contain other bodies, and they can act on the same light. Nothing in it acts on the body directly (`Free`, `Feels`). Put all of it into one classical wave. Then the body follows its own Schrödinger equation with the force of this wave, whatever the other bodies do (`own_law`). So a body that has a state of its own at the time zero has one at every later time, and this state obeys the equation of this body alone (`keeps_state`). For two such bodies a product of states stays a product. -/
namespace Bodylaw
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn)
open Inlight (Evolves drive)
open Friedmann (step step_at)
open Standstill Restless Onlyeven

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)} {P m : ℝ → Q ≃ₗᵢ[ℂ] Q} {R μ : ℝ → W ≃ₗᵢ[ℂ] W} {K : ℝ → Q →L[ℂ] Q} {G : ℝ → W →L[ℂ] W}

/-- **The body goes by its own law `P`** while the larger thing goes by the law `R`: what the body shows after `R t` is what it would show after `P t`. -/
def Free (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (R : ℝ → W ≃ₗᵢ[ℂ] W) : Prop := ∀ t X z, E X (R t z) = R t (E (carried P X t) z)

/-- **Of all that acts on the light, only `a k` acts on the body.** `g k` is what everything together does when it takes a quantum out of the wave `k`. The other terms in `g k` commute with the quantities of the body. -/
def Feels {κ : Type*} (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (a : κ → Q →L[ℂ] Q) (g : κ → W →L[ℂ] W) (s : Finset κ) : Prop := ∀ k ∈ s, ∀ X, acts (g k) (E X) = E (acts (a k) X)

omit [CompleteSpace Q] [CompleteSpace W] in
theorem carried_acts {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (R : ℝ → V ≃ₗᵢ[ℂ] V) (A B : V →L[ℂ] V) (t : ℝ) : acts (carried R A t) (carried R B t) = carried R (acts A B) t := ContinuousLinearMap.ext fun x => by
  simp only [acts, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, carried_at, LinearIsometryEquiv.apply_symm_apply, map_sub]

omit [CompleteSpace Q] [CompleteSpace W] in
theorem Free.carried (h : Free E P R) (X : Q →L[ℂ] Q) (t : ℝ) : carried R (E X) t = E (carried P X t) := ContinuousLinearMap.ext fun z => by
  rw [carried_at, h, LinearIsometryEquiv.symm_apply_apply]

omit [CompleteSpace Q] [CompleteSpace W] in
/-- Every quantity is a carried one. -/
theorem carried_back (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (Z : Q →L[ℂ] Q) (t : ℝ) : Standstill.carried P (((P t).toContinuousLinearEquiv : Q →L[ℂ] Q) * Z * ((P t).symm.toContinuousLinearEquiv : Q →L[ℂ] Q)) t = Z := ContinuousLinearMap.ext fun x => by
  rw [carried_at]
  show (P t).symm (P t (Z ((P t).symm (P t x)))) = Z x
  rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]

/-- The reverse of `Feels`: the reversed terms act on the body in the same way. -/
theorem Feels.back {κ : Type*} {a : κ → Q →L[ℂ] Q} {g : κ → W →L[ℂ] W} {s : Finset κ} (hE : Inside E) (h : Feels E a g s) {k : κ} (hk : k ∈ s) (X : Q →L[ℂ] Q) : acts (adjoint (g k)) (E X) = E (acts (adjoint (a k)) X) := by
  rw [acts_star, ← hE.star, h k hk, ← hE.star, acts_star, ← neg_one_smul ℂ, ← hE.smul, neg_one_smul]

omit [CompleteSpace Q] [CompleteSpace W] in
theorem acts_add {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (A B X : V →L[ℂ] V) : acts (A + B) X = acts A X + acts B X := by
  simp only [acts, add_mul, mul_add]; abel

omit [CompleteSpace Q] [CompleteSpace W] in
theorem acts_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (c : ℂ) (A X : V →L[ℂ] V) : acts (c • A) X = c • acts A X := by
  simp only [acts, smul_mul_assoc, mul_smul_comm, smul_sub]

omit [CompleteSpace Q] [CompleteSpace W] in
theorem acts_total {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (S : Finset ι) (A : ι → V →L[ℂ] V) (X : V →L[ℂ] V) : acts (∑ i ∈ S, A i) X = ∑ i ∈ S, acts (A i) X := by
  rw [acts, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]; rfl

/-- In a classical wave, only the force on the body itself acts on the body. -/
theorem Feels.drive {κ : Type*} {a : κ → Q →L[ℂ] Q} {g : κ → W →L[ℂ] W} {s : Finset κ} (hE : Inside E) (h : Feels E a g s) (ω : κ → ℝ) (c : κ → ℂ) (t : ℝ) (X : Q →L[ℂ] Q) : acts (Inlight.drive g ω s c t) (E X) = E (acts (Inlight.drive a ω s c t) X) := by
  have sum : ∀ F : κ → Q →L[ℂ] Q, E (∑ k ∈ s, F k) = ∑ k ∈ s, E (F k) := fun F =>
    map_sum (⟨⟨E, hE.add⟩, fun c A => hE.smul c A⟩ : (Q →L[ℂ] Q) →ₗ[ℂ] (W →L[ℂ] W)) F s
  rw [Inlight.drive, Inlight.drive, acts_total, acts_total, sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [acts_add, acts_add, hE.add, map_smulₛₗ, map_smulₛₗ, acts_smul, acts_smul, acts_smul, acts_smul, hE.smul, hE.smul, h k hk, h.back hE hk]

/-- **The body has a law of its own.** `μ` is the law of everything with the additional energy `G t`, and `m` is the law of the body alone with the additional energy `K t`. On the quantities of the body, `G t` acts as `K t` does. Then what the body shows after `μ t` is what it would show after `m t`. -/
theorem own_law [FiniteDimensional ℂ Q] (hE : Inside E) (free : Free E P R) (hμ : Evolves R μ G) (hm : Evolves P m K) (same : ∀ t X, acts (G t) (E X) = E (acts (K t) X)) : Free E m μ := fun t₀ X z => by
  set Y := carried m X t₀ with hY
  -- the way of the body, seen from its law without the wave
  let n : ℝ → Q →L[ℂ] Q := fun t => ((P t).symm.toContinuousLinearEquiv : Q →L[ℂ] Q) * ((m t).toContinuousLinearEquiv : Q →L[ℂ] Q)
  have dn : ∀ t, HasDerivAt n (-Complex.I • (carried P (K t) t * n t)) t := fun t => each_state fun w => by
    refine (hm.moves w t).congr_deriv ?_
    show _ = -Complex.I • (P t).symm (K t (P t ((P t).symm (m t w))))
    rw [LinearIsometryEquiv.apply_symm_apply]
  let Z : ℝ → Q →L[ℂ] Q := fun t => n t * Y * star (n t)
  have symK : ∀ t, star (carried P (K t) t) = carried P (K t) t := fun t => ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => by
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_inner_left, carried_at, carried_at, ← LinearIsometryEquiv.inner_map_map (P t), LinearIsometryEquiv.apply_symm_apply, ← adjoint_inner_left, hm.sym, ← LinearIsometryEquiv.inner_map_map (P t) _ y, LinearIsometryEquiv.apply_symm_apply]
  have dZ : ∀ t, HasDerivAt Z (-Complex.I • acts (carried P (K t) t) (Z t)) t := fun t => by
    have dS : HasDerivAt (fun t => star (n t)) (star (-Complex.I • (carried P (K t) t * n t))) t := (starL' ℝ (A := Q →L[ℂ] Q)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (dn t)
    refine (((dn t).mul_const Y).mul dS).congr_deriv ?_
    have e : star (-Complex.I • (carried P (K t) t * n t)) = Complex.I • (star (n t) * carried P (K t) t) := by
      rw [star_smul, star_mul, symK, star_neg, show star Complex.I = -Complex.I from Complex.conj_I, neg_neg]
    rw [e, acts]
    simp only [Z, smul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_smul, neg_mul, sub_neg_eq_add]
  have dE : ∀ t, HasDerivAt (fun t => E (Z t)) (E (-Complex.I • acts (carried P (K t) t) (Z t))) t := fun t => through hE.add hE.smul hE.small (dZ t)
  -- on the body, the force on everything is the force on the body
  have turnE : ∀ t, acts (carried R (G t) t) (E (Z t)) = E (acts (carried P (K t) t) (Z t)) := fun t => by
    obtain ⟨X', hX'⟩ : ∃ X', carried P X' t = Z t := ⟨_, carried_back P (Z t) t⟩
    rw [← hX', ← free.carried, carried_acts, same, free.carried, carried_acts]
  have symG : ∀ t (a b : W), ⟪carried R (G t) t a, b⟫_ℂ = ⟪a, carried R (G t) t b⟫_ℂ := fun t a b => by
    rw [carried_at, carried_at, ← LinearIsometryEquiv.inner_map_map (R t), LinearIsometryEquiv.apply_symm_apply, ← adjoint_inner_right, hμ.sym, ← LinearIsometryEquiv.inner_map_map (R t) a, LinearIsometryEquiv.apply_symm_apply]
  have dv : ∀ v t, HasDerivAt (fun t => (R t).symm (μ t v)) (-Complex.I • carried R (G t) t ((R t).symm (μ t v))) t := fun v t => by
    refine (hμ.moves v t).congr_deriv ?_
    rw [carried_at, LinearIsometryEquiv.apply_symm_apply]
  have const : ∀ y t, HasDerivAt (fun t => ⟪(R t).symm (μ t y), E (Z t) ((R t).symm (μ t z))⟫_ℂ) 0 t := fun y t => by
    have a := ((ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (dE t)).clm_apply (dv z t)
    refine ((dv y t).inner ℂ a).congr_deriv ?_
    show ⟪(R t).symm (μ t y), E (-Complex.I • acts (carried P (K t) t) (Z t)) ((R t).symm (μ t z)) + E (Z t) (-Complex.I • carried R (G t) t ((R t).symm (μ t z)))⟫_ℂ + ⟪-Complex.I • carried R (G t) t ((R t).symm (μ t y)), E (Z t) ((R t).symm (μ t z))⟫_ℂ = 0
    rw [hE.smul, ← turnE, inner_add_right, inner_smul_left, symG, ContinuousLinearMap.smul_apply, map_smul, inner_smul_right, inner_smul_right, acts, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, inner_sub_right, map_neg, Complex.conj_I]
    ring
  have start : ∀ x, (R 0).symm (μ 0 x) = x := fun x => by rw [hμ.start, LinearIsometryEquiv.symm_apply_apply]
  have n0 : n 0 = 1 := ContinuousLinearMap.ext fun x => by
    show (P 0).symm (m 0 x) = x
    rw [hm.start, LinearIsometryEquiv.symm_apply_apply]
  have Z0 : Z 0 = Y := by simp only [Z, n0, star_one, one_mul, mul_one]
  have Zt : Z t₀ = carried P X t₀ := ContinuousLinearMap.ext fun x => by
    have s : star (n t₀) x = (m t₀).symm (P t₀ x) := ext_inner_right ℂ fun y => by
      rw [ContinuousLinearMap.star_eq_adjoint, adjoint_inner_left]
      show ⟪x, (P t₀).symm (m t₀ y)⟫_ℂ = _
      rw [← LinearIsometryEquiv.inner_map_map (P t₀), LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.inner_map_map (m t₀) _ y, LinearIsometryEquiv.apply_symm_apply]
    show n t₀ (Y (star (n t₀) x)) = _
    rw [s, hY, carried_at, LinearIsometryEquiv.apply_symm_apply, carried_at]
    show (P t₀).symm (m t₀ _) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  refine (μ t₀).symm.injective (ext_inner_left ℂ fun y => ?_)
  rw [LinearIsometryEquiv.symm_apply_apply]
  have k := is_const_of_deriv_eq_zero (fun t => (const y t).differentiableAt) (fun t => (const y t).deriv) t₀ 0
  simp only [start, Z0, Zt] at k
  rw [← k, ← free.carried, carried_at, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.inner_map_map, ← LinearIsometryEquiv.inner_map_map (μ t₀) y, LinearIsometryEquiv.apply_symm_apply]

omit [CompleteSpace Q] [CompleteSpace W] in
/-- **A state of its own stays one, and it obeys the equation of the body alone.** The larger thing is in the state `x`, in which the body is in the state `q`. After the time `t` the body is in the state `m t q`. -/
theorem keeps_state (h : Free E m μ) {x : W} {q : Q} (own : E (step q q) x = x) (t : ℝ) : E (step (m t q) (m t q)) (μ t x) = μ t x := by
  have e : carried m (step (m t q) (m t q)) t = step q q := ContinuousLinearMap.ext fun v => by
    rw [carried_at, step_at, step_at, LinearIsometryEquiv.inner_map_map, map_smul, LinearIsometryEquiv.symm_apply_apply]
  rw [h, e, own]

#print axioms carried_acts
#print axioms Free.carried
#print axioms carried_back
#print axioms Feels.back
#print axioms acts_add
#print axioms acts_smul
#print axioms acts_total
#print axioms Feels.drive
#print axioms own_law
#print axioms keeps_state
end Bodylaw
