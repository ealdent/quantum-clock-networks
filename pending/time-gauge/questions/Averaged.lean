import Lawful
import Mathlib.Analysis.Calculus.Deriv.Comp

/- Which law does the rest obey? Let `H` be the energy operator of the universe, so that the symmetry changes a state `x` at the rate `K x = -i H x`, and let `c` put the states of the rest into the question at
   the reading `0`. The law is `c† H c`: the energy of the universe, averaged over the clock. The interaction between the clock and the rest is part of `H`, and no condition is put on it. -/
namespace Averaged
open Carried Lawful Filter Asymptotics
open scoped InnerProductSpace Topology

variable {J S : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup S] [InnerProductSpace ℂ S] {E : ℝ → J →ₗ[ℂ] J} {V : ℝ → J →ₗᵢ[ℂ] J}

/-- The product rule for a moving state under a moving symmetry. The symmetry has to be continuous on each state, and its energy need not be limited. -/
theorem product {x : ℝ → J} {x' y : J} {t : ℝ} (hx : HasDerivAt x x' t) (hy : HasDerivAt (fun s => V s (x t)) y t) (cont : ∀ z, Continuous fun s => V s z) : HasDerivAt (fun s => V s (x s)) (y + V t x') t := by
  have a : HasDerivAt (fun s => V s (x s - x t)) (V t x') t := by
    rw [hasDerivAt_iff_isLittleO] at hx ⊢
    have o₁ : (fun s => V s (x s - x t - (s - t) • x')) =o[𝓝 t] fun s => s - t := by
      rw [← isLittleO_norm_left] at hx ⊢
      simpa only [LinearIsometry.norm_map] using hx
    have o₂ : (fun s => (s - t) • (V s x' - V t x')) =o[𝓝 t] fun s => s - t := by
      have z : Tendsto (fun s => V s x' - V t x') (𝓝 t) (𝓝 0) := by
        have := ((cont x').tendsto t).sub_const (V t x')
        rwa [sub_self] at this
      have := (isBigO_refl (fun s : ℝ => s - t) (𝓝 t)).smul_isLittleO ((isLittleO_one_iff ℝ).mpr z)
      simpa using this
    refine (o₁.add o₂).congr_left fun s => ?_
    have : V s ((s - t) • x') = (s - t) • V s x' := LinearMapClass.map_smul_of_tower (V s) _ _
    rw [map_sub, this, smul_sub, sub_self, map_zero, sub_zero]; abel
  have := hy.add a
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply, map_sub]; abel

/-- The energy operator of the universe and of the rest, on the states `D` of the rest where both are defined. `K u` is the rate at which the symmetry changes the state `u` of the rest at the reading `0`, and
    `h u` is what the question lets through of this rate. The rest has a group of maps `w` with the rate `h`. -/
structure Energy (E : ℝ → J →ₗ[ℂ] J) (V : ℝ → J →ₗᵢ[ℂ] J) (c : S →ₗᵢ[ℂ] J) (D : Set S) (K : S → J) (h : S → S) (w : ℝ → S →ₗᵢ[ℂ] S) : Prop where
  dense : Dense D
  yes : ∀ u, E 0 (c u) = c u
  onto : ∀ x, E 0 x = x → ∃ u, c u = x
  whole : ∀ u ∈ D, HasDerivAt (fun t => V t (c u)) (K u) 0
  mean : ∀ u ∈ D, E 0 (K u) = c (h u)
  rest : ∀ u ∈ D, HasDerivAt (fun t => w t u) (h u) 0
  stays : ∀ t, ∀ u ∈ D, w t u ∈ D
  none : ∀ u, w 0 u = u
  add : ∀ s t u, w (s + t) u = w s (w t u)

variable {c : S →ₗᵢ[ℂ] J} {D : Set S} {K : S → J} {h : S → S} {w : ℝ → S →ₗᵢ[ℂ] S}

/-- **The rule exists.** Go back by the law of the rest and forward by the symmetry of the universe. The result changes only as much as the question does. -/
theorem rule (m : Moves E V) (cont : ∀ z, Continuous fun s => V s z) (e : Energy E V c D K h w) : Rule E D fun t => (V t).comp (c.comp (w (-t))) where
  dense := e.dense
  on t u := by
    have := m.shift t 0 (c (w (-t) u))
    rw [zero_add, e.yes] at this
    exact this.symm
  onto t x hx := by
    have back : ∀ y, V t (V (-t) y) = y := fun y => by rw [← m.add, add_neg_cancel, m.none]
    obtain ⟨u, hu⟩ := e.onto (V (-t) x) (by
      have := m.shift (-t) t x
      rw [add_neg_cancel, hx] at this
      exact this.symm)
    refine ⟨w t u, ?_⟩
    simp only [LinearIsometry.coe_comp, Function.comp_apply]
    rw [← e.add, neg_add_cancel, e.none, hu, back]
  rate u hu := by
    refine ⟨fun t => V t (K (w (-t) u)) + V t (c (-h (w (-t) u))), ?_, fun t => ?_, fun t => ?_⟩
    · intro t
      have := m.shift t 0 (c (w (-t) u))
      rw [zero_add, e.yes] at this
      exact this.symm
    · have dv := e.stays (-t) u hu
      -- The law runs backwards at the rate `-h`.
      have a : HasDerivAt (fun s => w (-s) u) (-h (w (-t) u)) t := by
        have r : HasDerivAt (fun s : ℝ => -(s - t)) (-1) t := ((hasDerivAt_id t).sub_const t).neg
        have r₀ : HasDerivAt (fun s => w s (w (-t) u)) (h (w (-t) u)) (-(t - t)) := by rw [sub_self, neg_zero]; exact e.rest _ dv
        have := r₀.scomp t r
        rw [neg_one_smul] at this
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        simp only [Function.comp_apply]
        rw [← e.add]; congr 2; ring
      have b : HasDerivAt (fun s => c (w (-s) u)) (c (-h (w (-t) u))) t := (c.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t a
      have d : HasDerivAt (fun s => V s (c (w (-t) u))) (V t (K (w (-t) u))) t := by
        have u₀ : HasDerivAt (fun s => V s (c (w (-t) u))) (K (w (-t) u)) (t - t) := by rw [sub_self]; exact e.whole _ dv
        have := ((V t).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (u₀.comp_sub_const t t)
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', LinearIsometry.coe_toContinuousLinearMap]
        rw [← m.add]; congr 2; ring
      exact product b d cont
    · have dv := e.stays (-t) u hu
      have s₁ := m.shift t 0 (K (w (-t) u))
      have s₂ := m.shift t 0 (c (-h (w (-t) u)))
      rw [zero_add] at s₁ s₂
      rw [map_add, ← s₁, ← s₂, e.mean _ dv, e.yes, map_neg, map_neg, add_neg_cancel]

/-- **Schrödinger's equation for any clock.** In a state that the symmetry leaves unchanged the rest is in the state `w t u` at the reading `t`, and `w` is generated by the energy of the universe averaged over
    the clock. The clock and the rest may act on each other in any way. -/
theorem schrodinger (q : Asks E) (m : Moves E V) (e : Energy E V c D K h w) {Ψ : J} (hΨ : ∀ t, V t Ψ = Ψ) :
    ∃ u, c u = E 0 Ψ ∧ ∀ t, E t Ψ = (V t).comp (c.comp (w (-t))) (w t u) := by
  obtain ⟨u, hu⟩ := e.onto (E 0 Ψ) (q.twice 0 Ψ)
  refine ⟨u, hu, fun t => ?_⟩
  have := m.shift t 0 Ψ
  rw [zero_add, hΨ] at this
  simp only [LinearIsometry.coe_comp, Function.comp_apply]
  rw [← e.add, neg_add_cancel, e.none, hu, ← this]

/-- The history solves the equation `ψ' = h ψ` at every reading. -/
theorem equation (e : Energy E V c D K h w) {u : S} (hu : u ∈ D) (t : ℝ) : HasDerivAt (fun t => w t u) (h (w t u)) t := by
  have r₀ : HasDerivAt (fun s => w s (w t u)) (h (w t u)) (t - t) := by rw [sub_self]; exact e.rest _ (e.stays t u hu)
  have := r₀.comp_sub_const t t
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  show w s u = w (s - t) (w t u)
  rw [← e.add, sub_add_cancel]

/-- **When does the rest change?** It stays in the state `u`, up to a factor, if and only if `u` is a state of fixed averaged energy. -/
theorem still (e : Energy E V c D K h w) {u : S} (hu : u ∈ D) {z : ℝ → ℂ} {z' : ℂ} (hz : HasDerivAt z z' 0) (s : ∀ t, w t u = z t • u) : h u = z' • u := by
  have a := e.rest u hu
  have b : HasDerivAt (fun t => z t • u) (z' • u) 0 := hz.smul_const u
  exact a.unique ((funext s : (fun t => w t u) = _) ▸ b)

#print axioms product
#print axioms rule
#print axioms schrodinger
#print axioms equation
#print axioms still
end Averaged
