import Represent
import Stepwise
import Mathlib.Analysis.Calculus.Deriv.Inv

/- A clock that does not act on the rest, moved by any group of symmetries. A state of the universe can then be named by a reading `t` of the clock and a state `u` of the rest, `D t u`, so that the product of two such
   states is a number of the clock times the product of the states of the rest. Is the comparison by neighbouring questions the comparison by names? -/
namespace Aloof
open Carried Stepwise Represent Filter
open scoped InnerProductSpace Topology

variable {J S : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup S] [InnerProductSpace ℂ S] {E : ℝ → J →ₗ[ℂ] J} {P D : ℝ → S →ₗᵢ[ℂ] J} {l : ℝ → ℝ → ℂ}

/-- **It is, up to a number.** For a clock that does not act on the rest, the state that the questions carry from the reading `0` to the reading `t` has the same name, up to a number that is the same for all states. -/
theorem named (q : Asks E) (r : Rule E Set.univ P) (on : ∀ t u, E t (D t u) = D t u) (hl : ∀ s t u v, ⟪D s u, D t v⟫_ℂ = l s t * ⟪u, v⟫_ℂ) (onto : ∀ t x, E t x = x → ∃ u, D t u = x) (start : ∀ u, P 0 u = D 0 u) (t : ℝ) :
    ∃ z : ℂ, ∀ u, P t u = z • D t u := by
  by_cases o : ∀ u : S, u = 0
  · exact ⟨0, fun u => by rw [o u]; simp⟩
  push_neg at o
  obtain ⟨u₀, hu₀⟩ := o
  have n0 : ⟪u₀, u₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hu₀
  choose T hT using fun s u => onto s (P s u) (r.on s u)
  have TI : ∀ s u v, ⟪T s u, T s v⟫_ℂ = ⟪u, v⟫_ℂ := fun s u v => by rw [← (D s).inner_map_map, hT, hT, (P s).inner_map_map]
  have T0 : ∀ u, T 0 u = u := fun u => (D 0).injective (by rw [hT, start])
  have hl' : ∀ s t u v, ⟪D t v, D s u⟫_ℂ = starRingEnd ℂ (l s t) * ⟪v, u⟫_ℂ := fun s t u v => by rw [← inner_conj_symm, hl, map_mul, inner_conj_symm]
  have one : ∀ s, l s s = 1 := fun s => by
    have := hl s s u₀ u₀
    rw [(D s).inner_map_map] at this
    exact (mul_right_cancel₀ n0 (by rw [one_mul]; exact this)).symm
  have ask : ∀ s t u, E t (D s u) = starRingEnd ℂ (l s t) • D t u := fun s t u => by
    obtain ⟨y, hy⟩ := onto t (E t (D s u)) (q.twice t _)
    rw [← hy, ← map_smul]; congr 1
    refine ext_inner_left ℂ fun v => ?_
    rw [← (D t).inner_map_map, hy, ← q.both, on, hl', inner_smul_right]
  -- Products of four states do not see the number, and they do not change.
  have fixed : ∀ u v u' v' s, ⟪T s u, v⟫_ℂ * ⟪v', T s u'⟫_ℂ = ⟪u, v⟫_ℂ * ⟪v', u'⟫_ℂ := fun u v u' v' => by
    have d : ∀ t, HasDerivAt (fun s => ⟪T s u, v⟫_ℂ * ⟪v', T s u'⟫_ℂ) 0 t := fun t => by
      obtain ⟨f, hf⟩ := r.rate u (Set.mem_univ _)
      obtain ⟨f', hf'⟩ := r.rate u' (Set.mem_univ _)
      obtain ⟨f₀, hf₀⟩ := r.rate u₀ (Set.mem_univ _)
      have a : HasDerivAt (fun s => ⟪P s u, D t v⟫_ℂ) 0 t := by
        have := (hf.rate t).inner ℂ (hasDerivAt_const t (D t v))
        rwa [inner_zero_right, zero_add, ← on t v, ← q.both, hf.none, inner_zero_left, on t v] at this
      have b : HasDerivAt (fun s => ⟪D t v', P s u'⟫_ℂ) 0 t := by
        have := (hasDerivAt_const t (D t v')).inner ℂ (hf'.rate t)
        rwa [inner_zero_left, add_zero, ← on t v', q.both, hf'.none, inner_zero_right, on t v'] at this
      let G : J →L[ℂ] J := (E t).mkContinuous 1 fun x => by rw [one_mul]; exact short q t x
      have c : HasDerivAt (fun s => ⟪P s u₀, G (P s u₀)⟫_ℂ) 0 t := by
        have g : HasDerivAt (fun s => G (P s u₀)) (G (f₀ t)) t := (G.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hf₀.rate t)
        have := (hf₀.rate t).inner ℂ g
        have e₁ : G (f₀ t) = 0 := hf₀.none t
        have e₂ : ⟪f₀ t, G (P t u₀)⟫_ℂ = 0 := by show ⟪f₀ t, E t (P t u₀)⟫_ℂ = 0; rw [← q.both, hf₀.none, inner_zero_left]
        rwa [e₁, e₂, inner_zero_right, add_zero] at this
      have ec : ∀ s, ⟪P s u₀, G (P s u₀)⟫_ℂ = l s t * starRingEnd ℂ (l s t) * ⟪u₀, u₀⟫_ℂ := fun s => by
        show ⟪P s u₀, E t (P s u₀)⟫_ℂ = _
        rw [← hT, ask, inner_smul_right, hl, TI]; ring
      have at_t : ⟪P t u₀, G (P t u₀)⟫_ℂ = ⟪u₀, u₀⟫_ℂ := by rw [ec, one, map_one, one_mul, one_mul]
      have big : ∀ᶠ s in 𝓝 t, ⟪P s u₀, G (P s u₀)⟫_ℂ ≠ 0 := c.continuousAt.eventually_ne (by rw [at_t]; exact n0)
      have m := ((a.mul b).mul_const ⟪u₀, u₀⟫_ℂ).div c (by rw [at_t]; exact n0)
      have z : ((0 * ⟪D t v', P t u'⟫_ℂ + ⟪P t u, D t v⟫_ℂ * 0) * ⟪u₀, u₀⟫_ℂ * ⟪P t u₀, G (P t u₀)⟫_ℂ - ⟪P t u, D t v⟫_ℂ * ⟪D t v', P t u'⟫_ℂ * ⟪u₀, u₀⟫_ℂ * 0) / ⟪P t u₀, G (P t u₀)⟫_ℂ ^ 2 = 0 := by simp
      refine (m.congr_deriv z).congr_of_eventuallyEq ?_
      filter_upwards [big] with s hs
      show _ = ⟪P s u, D t v⟫_ℂ * ⟪D t v', P s u'⟫_ℂ * ⟪u₀, u₀⟫_ℂ / ⟪P s u₀, G (P s u₀)⟫_ℂ
      rw [eq_div_iff hs, ec, ← hT s u, ← hT s u', hl, hl']; ring
    intro s
    have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) s 0
    simpa only [T0] using this
  refine ⟨⟪u₀, T t u₀⟫_ℂ / ⟪u₀, u₀⟫_ℂ, fun u => ?_⟩
  rw [← hT, ← map_smul]; congr 1
  refine ext_inner_left ℂ fun v => ?_
  have := fixed u₀ (T t u₀) u v t
  rw [TI] at this
  rw [inner_smul_right, div_mul_eq_mul_div, eq_div_iff n0, ← this, mul_comm]

variable {I G : Type*} [Group G] {F : G → J →ₗ[ℂ] J} {V : G →* (J ≃ₗᵢ[ℂ] J)} {c : S →ₗᵢ[ℂ] J} {γ : I → ℝ → G} {w : I → ℝ → (S ≃ₗᵢ[ℂ] S)}

/-- **A clock that does not act on the rest gives the rest the symmetry of the universe.** Let the group act on the clock and on the rest separately, on the rest by `B`: the products of the states that the clock at two
    places of the group makes with the rest are a number times those of the rest. Then the law of the rest along each symmetry is `B` up to a number, and all routes with the same end agree up to a number. -/
theorem alone (m : Moved F V c γ w) (q : ∀ i, Asks fun t => F (γ i t)) (B : G →* (S ≃ₗᵢ[ℂ] S)) {l : G → G → ℂ} (hl : ∀ g g' u v, ⟪V g (c ((B g)⁻¹ u)), V g' (c ((B g')⁻¹ v))⟫_ℂ = l g g' * ⟪u, v⟫_ℂ)
    (g0 : ∀ i, γ i 0 = 1) (w0 : ∀ i, w i 0 = 1) (gen : ∀ g, ∃ l, place γ l = g) :
    (∀ i t, ∃ z : ℂ, ∀ u, w i t u = z • B (γ i t) u) ∧ ∀ r r', place γ r = place γ r' → ∃ z : ℂ, ∀ u, same V c γ w r u = z • same V c γ w r' u := by
  have law : ∀ i t, ∃ z : ℂ, ∀ u, w i t u = z • B (γ i t) u := fun i t => by
    have sh : ∀ g x, F g (V g x) = V g (F 1 x) := fun g x => by have := m.shift g 1 x; rwa [mul_one, eq_comm] at this
    obtain ⟨z, hz⟩ := named (D := fun t => (V (γ i t)).toLinearIsometry.comp (c.comp (B (γ i t))⁻¹.toLinearIsometry)) (l := fun s t => l (γ i s) (γ i t)) (q i) (m.rule i)
      (fun t u => by
        show F (γ i t) (V (γ i t) (c _)) = V (γ i t) (c _)
        rw [sh, m.yes])
      (fun s t u v => hl _ _ u v)
      (fun t x hx => by
        have back : V (γ i t) (V (γ i t)⁻¹ x) = x := by show (V (γ i t) * V (γ i t)⁻¹) x = x; rw [← map_mul, mul_inv_cancel, map_one]; rfl
        obtain ⟨u, hu⟩ := m.onto (V (γ i t)⁻¹ x) (by
          have := m.shift (γ i t)⁻¹ (γ i t) x
          rwa [inv_mul_cancel, show F (γ i t) x = x from hx, eq_comm] at this)
        refine ⟨B (γ i t) u, ?_⟩
        show V (γ i t) (c ((B (γ i t))⁻¹ (B (γ i t) u))) = x
        rw [show (B (γ i t))⁻¹ (B (γ i t) u) = u from (B (γ i t)).symm_apply_apply u, hu, back])
      (fun u => by
        show V (γ i 0) (c ((w i 0)⁻¹ u)) = V (γ i 0) (c ((B (γ i 0))⁻¹ u))
        rw [g0, w0, map_one B]) t
    refine ⟨z⁻¹, fun u => ?_⟩
    have e : V (γ i t) (c ((w i t)⁻¹ (w i t u))) = z • V (γ i t) (c ((B (γ i t))⁻¹ (w i t u))) := hz (w i t u)
    rw [show (w i t)⁻¹ (w i t u) = u from (w i t).symm_apply_apply u, ← map_smul, ← map_smul] at e
    have e := congrArg (B (γ i t)) (c.injective ((V (γ i t)).injective e))
    rw [map_smul, show B (γ i t) ((B (γ i t))⁻¹ (w i t u)) = w i t u from (B (γ i t)).apply_symm_apply _] at e
    by_cases o : u = 0
    · rw [o]; simp
    have z0 : z ≠ 0 := by
      rintro rfl
      rw [zero_smul] at e
      exact o ((B (γ i t)).injective (by rw [e, map_zero]))
    rw [e, smul_smul, inv_mul_cancel₀ z0, one_smul]
  exact ⟨law, (rays gen).mpr ⟨B, map_one B, fun g g' => ⟨1, fun u => by rw [one_smul, map_mul]; rfl⟩, law⟩⟩

#print axioms named
#print axioms alone
end Aloof
