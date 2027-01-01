import Averaged
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Symmetric

/- Nothing is left to assume. Take a universe with a symmetry, and any yes/no question that the symmetry changes smoothly. Then the rule that compares the rest at different readings exists, the law of the rest
   exists, and every unchanged state of the universe contains a history that obeys Schrödinger's equation. -/
namespace Always
open Carried Lawful Averaged NormedSpace
open scoped InnerProductSpace

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

section law
variable [CompleteSpace S] {h : S →L[ℂ] S}

/-- The group of maps with the rate `h`. -/
theorem flow (h : S →L[ℂ] S) (u : S) (t : ℝ) : HasDerivAt (fun t : ℝ => exp ℝ (t • h) u) (h (exp ℝ (t • h) u)) t := by
  have a : HasDerivAt (fun t : ℝ => exp ℝ (t • h)) (h * exp ℝ (t • h)) t := hasDerivAt_exp_smul_const' h t
  exact ((ContinuousLinearMap.apply ℂ S u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t a

theorem flow_add (h : S →L[ℂ] S) (s t : ℝ) (u : S) : exp ℝ ((s + t) • h) u = exp ℝ (s • h) (exp ℝ (t • h) u) := by
  have c : Commute (s • h) (t • h) := ((Commute.refl h).smul_left s).smul_right t
  rw [add_smul, exp_add_of_commute c]; rfl

theorem flow_norm (skew : ∀ u v, ⟪h u, v⟫_ℂ = -⟪u, h v⟫_ℂ) (t : ℝ) (u : S) : ‖exp ℝ (t • h) u‖ = ‖u‖ := by
  have d : ∀ t, HasDerivAt (fun t : ℝ => ⟪exp ℝ (t • h) u, exp ℝ (t • h) u⟫_ℂ) 0 t := fun t => by
    have := (flow h u t).inner ℂ (flow h u t)
    rwa [skew, add_neg_cancel] at this
  have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  simp only [zero_smul, exp_zero, ContinuousLinearMap.one_apply] at e
  rw [@norm_eq_sqrt_re_inner ℂ, e, ← @norm_eq_sqrt_re_inner ℂ]

/-- The same as maps that keep lengths. -/
noncomputable def evolve (skew : ∀ u v, ⟪h u, v⟫_ℂ = -⟪u, h v⟫_ℂ) (t : ℝ) : S →ₗᵢ[ℂ] S := ⟨(exp ℝ (t • h) : S →L[ℂ] S).toLinearMap, flow_norm skew t⟩

end law

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {E : ℝ → J →ₗ[ℂ] J} {V : ℝ → J →ₗᵢ[ℂ] J} {c : S →ₗᵢ[ℂ] J}

/-- **The energy of the rest exists.** If each state of the rest changes smoothly under the symmetry, then what the question lets through of the change is a bounded operator `h` on the rest, and `i h` is
    symmetric, as an energy has to be. -/
theorem energy [CompleteSpace S] (q : Asks E) (m : Moves E V) (yes : ∀ u, E 0 (c u) = c u) (onto : ∀ x, E 0 x = x → ∃ u, c u = x) {K : S → J} (hK : ∀ u, HasDerivAt (fun t => V t (c u)) (K u) 0) :
    ∃ h : S →L[ℂ] S, (∀ u, E 0 (K u) = c (h u)) ∧ ∀ u v, ⟪h u, v⟫_ℂ = -⟪u, h v⟫_ℂ := by
  choose f hf using fun u => onto (E 0 (K u)) (q.twice 0 _)
  have addK : ∀ u v, K (u + v) = K u + K v := fun u v => (hK (u + v)).unique (by simpa only [map_add] using (hK u).add (hK v))
  have smulK : ∀ (z : ℂ) u, K (z • u) = z • K u := fun z u => (hK (z • u)).unique (by simpa only [map_smul] using (hK u).const_smul z)
  let g : S →ₗ[ℂ] S :=
    { toFun := f
      map_add' := fun u v => c.injective (by rw [map_add, hf, hf, hf, addK, map_add])
      map_smul' := fun z u => c.injective (by rw [map_smul, hf, hf, smulK, map_smul, RingHom.id_apply]) }
  have hg : ∀ u, c (g u) = E 0 (K u) := hf
  -- Lengths do not change, so the rate has no real part.
  have skew : ∀ u v, ⟪g u, v⟫_ℂ = -⟪u, g v⟫_ℂ := fun u v => by
    have a := (hK u).inner ℂ (hK v)
    simp only [LinearIsometry.inner_map_map, m.none] at a
    have b := a.unique (hasDerivAt_const (0 : ℝ) ⟪u, v⟫_ℂ)
    have e₁ : ⟪g u, v⟫_ℂ = ⟪K u, c v⟫_ℂ := by rw [← c.inner_map_map, hg, q.both, yes]
    have e₂ : ⟪u, g v⟫_ℂ = ⟪c u, K v⟫_ℂ := by rw [← c.inner_map_map, hg, ← q.both, yes]
    rw [e₁, e₂]; exact eq_neg_of_add_eq_zero_right b
  have sym : (Complex.I • g).IsSymmetric := fun u v => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, skew, Complex.conj_I]; ring
  have cont : Continuous g := by
    have : (g : S → S) = fun u => (-Complex.I) • (Complex.I • g) u := funext fun u => by rw [LinearMap.smul_apply, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    rw [this]; exact sym.continuous.const_smul _
  exact ⟨⟨g, cont⟩, fun u => (hg u).symm, skew⟩

/-- **Time out of any changing question.** Let `V` be a symmetry of the universe and let it move the yes/no question `E 0` to the questions `E t`, changing each "yes" state smoothly. Then there is exactly one rule `P`
    that compares the rest at different readings, made of the questions alone, and there is an energy operator of the rest. In every state of the universe that the symmetry leaves unchanged, the rest obeys
    Schrödinger's equation with this energy at all readings. The clock and the rest may act on each other in any way. -/
theorem always [CompleteSpace S] (q : Asks E) (m : Moves E V) (cont : ∀ z, Continuous fun s => V s z) (yes : ∀ u, E 0 (c u) = c u) (onto : ∀ x, E 0 x = x → ∃ u, c u = x) {K : S → J}
    (hK : ∀ u, HasDerivAt (fun t => V t (c u)) (K u) 0) :
    ∃ (P : ℝ → S →ₗᵢ[ℂ] J) (h : S →L[ℂ] S), Rule E Set.univ P ∧ (∀ u, P 0 u = c u) ∧ (∀ u, E 0 (K u) = c (h u)) ∧ (∀ u v, ⟪h u, v⟫_ℂ = -⟪u, h v⟫_ℂ) ∧
      ∀ Ψ, (∀ t, V t Ψ = Ψ) → ∃ ψ : ℝ → S, (∀ t, E t Ψ = P t (ψ t)) ∧ ∀ t, HasDerivAt ψ (h (ψ t)) t := by
  obtain ⟨h, mean, skew⟩ := energy q m yes onto hK
  have e : Energy E V c Set.univ K h (evolve skew) :=
    { dense := dense_univ, yes := yes, onto := onto, whole := fun u _ => hK u, mean := fun u _ => mean u
      rest := fun u _ => by have := flow h u 0; rwa [zero_smul, exp_zero] at this
      stays := fun _ _ _ => Set.mem_univ _
      none := fun u => by show exp ℝ ((0 : ℝ) • h) u = u; rw [zero_smul, exp_zero]; rfl
      add := fun s t u => flow_add h s t u }
  refine ⟨_, h, rule m cont e, fun u => ?_, mean, skew, fun Ψ hΨ => ?_⟩
  · simp only [LinearIsometry.coe_comp, Function.comp_apply, neg_zero, m.none, e.none]
  · obtain ⟨u, _, hu⟩ := schrodinger q m e hΨ
    exact ⟨fun t => evolve skew t u, hu, fun t => flow h u t⟩

#print axioms flow
#print axioms flow_norm
#print axioms energy
#print axioms always
end Always
