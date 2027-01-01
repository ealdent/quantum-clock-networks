import Carried
import Solve

/- What needs a symmetry, and what does not? Take any questions that change smoothly with `t`. No symmetry moves them. They still supply a rule that says what is the same state of the rest at different readings, and so they
   give a history. (The rule was found by Kato in 1950.) -/
namespace Gradual
open Carried Filter Asymptotics
open scoped InnerProductSpace Topology

variable {J S : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J] [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- Yes/no questions `F t` that change smoothly: `F' t x` is the rate at which the answer for the state `x` changes. -/
structure Smooth (F F' : ℝ → J →L[ℂ] J) : Prop where
  twice : ∀ t x, F t (F t x) = F t x
  both : ∀ t x y, ⟪F t x, y⟫_ℂ = ⟪x, F t y⟫_ℂ
  rate : ∀ x t, HasDerivAt (fun t => F t x) (F' t x) t
  cont : ∀ x, Continuous fun t => F' t x

variable {F F' : ℝ → J →L[ℂ] J}

omit [CompleteSpace J] in
theorem shrinks (s : Smooth F F') (t : ℝ) (x : J) : ‖F t x‖ ≤ ‖x‖ := by
  by_cases z : ‖F t x‖ = 0
  · rw [z]; exact norm_nonneg _
  have : ‖F t x‖ * ‖F t x‖ ≤ ‖F t x‖ * ‖x‖ := by
    calc ‖F t x‖ * ‖F t x‖ = ‖⟪F t x, F t x⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq]
      _ = ‖⟪F t x, x⟫_ℂ‖ := by rw [← s.both t (F t x) x, s.twice]
      _ ≤ _ := norm_inner_le_norm _ _
  exact le_of_mul_le_mul_left this (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))

omit [CompleteSpace J] in
/-- The product rule. -/
theorem product (s : Smooth F F') {y : ℝ → J} {y' : J} {t : ℝ} (hy : HasDerivAt y y' t) : HasDerivAt (fun r => F r (y r)) (F' t (y t) + F t y') t := by
  have a : HasDerivAt (fun r => F r (y r - y t)) (F t y') t := by
    rw [hasDerivAt_iff_isLittleO] at hy ⊢
    have o₁ : (fun r => F r (y r - y t - (r - t) • y')) =o[𝓝 t] fun r => r - t := by
      refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun r => ?_)) hy
      rw [one_mul]; exact shrinks s r _
    have o₂ : (fun r => (r - t) • (F r y' - F t y')) =o[𝓝 t] fun r => r - t := by
      have z : Tendsto (fun r => F r y' - F t y') (𝓝 t) (𝓝 0) := by
        have := (s.rate y' t).continuousAt.tendsto.sub_const (F t y')
        rwa [sub_self] at this
      have := (isBigO_refl (fun r : ℝ => r - t) (𝓝 t)).smul_isLittleO ((isLittleO_one_iff ℝ).mpr z)
      simpa using this
    refine (o₁.add o₂).congr_left fun r => ?_
    have : F r ((r - t) • y') = (r - t) • F r y' := LinearMapClass.map_smul_of_tower (F r) _ _
    rw [map_sub, this, smul_sub, sub_self, map_zero, sub_zero]; abel
  have := (s.rate (y t) t).add a
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp only [Pi.add_apply, map_sub]; abel

omit [CompleteSpace J] in
/-- Within the question the rate has nothing: `F F' F = 0`. -/
theorem middle (s : Smooth F F') (t : ℝ) (x : J) : F t (F' t (F t x)) = 0 := by
  have a := product s (s.rate x t)
  have b : (fun r => F r (F r x)) = fun r => F r x := funext fun r => s.twice r x
  rw [b] at a
  have c := (s.rate x t).unique a
  have d := congrArg (F t) c
  rw [map_add, s.twice] at d
  exact left_eq_add.mp (by rw [add_comm]; exact d)

omit [CompleteSpace J] in
theorem steady {z : ℝ → J} {z' : ℝ → J} (d : ∀ t, HasDerivAt z (z' t) t) (o : ∀ t, ⟪z t, z' t⟫_ℂ = 0) (r t : ℝ) : ‖z r‖ = ‖z t‖ := by
  have e : ∀ t, HasDerivAt (fun t => ⟪z t, z t⟫_ℂ) 0 t := fun t => by
    have := (d t).inner ℂ (d t)
    rwa [← inner_conj_symm (z' t), o, map_zero, add_zero] at this
  have := is_const_of_deriv_eq_zero (fun t => (e t).differentiableAt) (fun t => (e t).deriv) r t
  rw [@norm_eq_sqrt_re_inner ℂ, this, ← @norm_eq_sqrt_re_inner ℂ]

/-- Every "yes" state at the reading `a` is carried along to all other readings. -/
theorem carry (s : Smooth F F') (a : ℝ) {u : J} (hu : F a u = u) : ∃ y : ℝ → J, y a = u ∧ Along (fun t => (F t : J →ₗ[ℂ] J)) y fun t => F' t (y t) := by
  obtain ⟨y, y0, hy⟩ := Solve.exists_at (A := fun t => (F' t).restrictScalars ℝ) s.cont a u
  have hy : ∀ t, HasDerivAt y (F' t (y t)) t := hy
  -- The part `z` outside the question stays zero.
  let z : ℝ → J := fun t => y t - F t (y t)
  have dz : ∀ t, HasDerivAt z (-F t (F' t (y t))) t := fun t => ((hy t).sub (product s (hy t))).congr_deriv (by abel)
  have Fz : ∀ t, F t (z t) = 0 := fun t => by show F t (y t - F t (y t)) = 0; rw [map_sub, s.twice, sub_self]
  have nz := steady dz fun t => by rw [inner_neg_right, ← s.both, Fz, inner_zero_left, neg_zero]
  have on : ∀ t, F t (y t) = y t := fun t => by
    have h := nz t a
    have : z a = 0 := by show y a - F a (y a) = 0; rw [y0, hu, sub_self]
    rw [this, norm_zero, norm_eq_zero] at h
    exact (sub_eq_zero.mp h).symm
  exact ⟨y, y0, on, hy, fun t => by
    show F t (F' t (y t)) = 0
    rw [← on t]; exact middle s t _⟩

omit [CompleteSpace J] in
theorem only {φ φ' χ χ' : ℝ → J} (s : Smooth F F') (h : Along (fun t => (F t : J →ₗ[ℂ] J)) φ φ') (h' : Along (fun t => (F t : J →ₗ[ℂ] J)) χ χ') {a : ℝ} (e : φ a = χ a) (t : ℝ) : φ t = χ t := by
  have d : ∀ t, HasDerivAt (fun t => φ t - χ t) (φ' t - χ' t) t := fun t => (h.rate t).sub (h'.rate t)
  have := steady d (fun t => by
    have a : F t (φ t - χ t) = φ t - χ t := by rw [map_sub]; exact congrArg₂ _ (h.on t) (h'.on t)
    have b : F t (φ' t - χ' t) = 0 := by rw [map_sub]; exact (congrArg₂ _ (h.none t) (h'.none t)).trans (sub_self 0)
    show ⟪φ t - χ t, φ' t - χ' t⟫_ℂ = 0
    rw [← a, s.both, b, inner_zero_right]) t a
  rw [e, sub_self, norm_zero, norm_eq_zero] at this
  exact sub_eq_zero.mp this

/-- **Every smooth family of questions gives a history.** No symmetry is needed. Let the questions `F t` change smoothly with `t`, and let `c` put the states of the rest into the first question. Then there is a rule `P` that says what is the
    same state of the rest at different readings. Every state `Ψ` of the universe has one history `ψ` under this rule. -/
theorem history (s : Smooth F F') {c : S →ₗᵢ[ℂ] J} (yes : ∀ u, F 0 (c u) = c u) (onto : ∀ x, F 0 x = x → ∃ u, c u = x) :
    ∃ P : ℝ → S →ₗᵢ[ℂ] J, Rule (fun t => (F t : J →ₗ[ℂ] J)) Set.univ P ∧ (∀ u, P 0 u = c u) ∧ ∀ Ψ, ∃! ψ : ℝ → S, ∀ t, F t Ψ = P t (ψ t) := by
  choose y y0 hy using fun u => carry s 0 (yes u)
  have q : Asks fun t => (F t : J →ₗ[ℂ] J) := ⟨s.twice, s.both⟩
  have lin : ∀ (z : ℂ) u v t, y (z • u + v) t = z • y u t + y v t := fun z u v => by
    refine only s (hy _) ⟨fun t => ?_, fun t => ((hy u).rate t).const_smul z |>.add ((hy v).rate t), fun t => ?_⟩ (a := 0) (by rw [y0, y0, y0, map_add, map_smul])
    · rw [map_add, map_smul, (hy u).on, (hy v).on]
    · rw [map_add, map_smul, (hy u).none, (hy v).none, smul_zero, add_zero]
  have zero : ∀ t, y 0 t = 0 := fun t => by
    have := lin 1 0 0 t
    rw [one_smul, one_smul, add_zero] at this
    exact left_eq_add.mp this
  let P : ℝ → S →ₗᵢ[ℂ] J := fun t => LinearMap.isometryOfInner
    { toFun := fun u => y u t
      map_add' := fun u v => by have := lin 1 u v t; rwa [one_smul, one_smul] at this
      map_smul' := fun z u => by have := lin z u 0 t; rwa [add_zero, zero, add_zero] at this } fun u v => by
        have := kept q (hy u) (hy v) t 0
        rw [y0, y0, c.inner_map_map] at this
        exact this
  have hP : ∀ t u, P t u = y u t := fun _ _ => rfl
  have on : ∀ t x, F t x = x → ∃ u, P t u = x := fun t x hx => by
    -- Carry `x` back to the first reading.
    obtain ⟨χ, χt, hχ⟩ := carry s t hx
    obtain ⟨u, hu⟩ := onto (χ 0) (hχ.on 0)
    exact ⟨u, by rw [hP, ← χt]; exact only s (hy u) hχ (a := 0) ((y0 u).trans hu) t⟩
  refine ⟨P, ⟨dense_univ, fun t u => (hy u).on t, on, fun u _ => ⟨_, hy u⟩⟩, fun u => y0 u, fun Ψ => ?_⟩
  choose ψ hψ using fun t => on t (F t Ψ) (s.twice t Ψ)
  exact ⟨ψ, fun t => (hψ t).symm, fun ψ' h => funext fun t => (P t).injective (by rw [← h, hψ])⟩

omit [CompleteSpace J] in
/-- **Where the law comes from.** Take all states of the universe, not only those that never change. Suppose the history of each of them obeys one law: the rate of change of `ψ` at the reading `t` is a function `G t` of `ψ t`. Then the
    questions do not change at all, and nothing happens. So the rest has a law only because the state of the universe is not just any state. -/
theorem lawless (s : Smooth F F') {P : ℝ → S →ₗᵢ[ℂ] J} (r : Rule (fun t => (F t : J →ₗ[ℂ] J)) Set.univ P) (G : ℝ → S → S) (law : ∀ (Ψ : J) (ψ : ℝ → S), (∀ t, F t Ψ = P t (ψ t)) → ∀ t, HasDerivAt ψ (G t (ψ t)) t) (t : ℝ) : F' t = 0 := by
  have half : ∀ x, F' t (F t x) = 0 := fun x => by
    obtain ⟨u, hu⟩ := r.onto t (F t x) (s.twice t x)
    obtain ⟨φ', a⟩ := r.rate u (Set.mem_univ u)
    have same : φ' t = F' t (F t x) := by
      have b := product s (a.rate t)
      have c : (fun r => F r (P r u)) = fun r => P r u := funext fun r => a.on r
      rw [c, show F t (φ' t) = 0 from a.none t, add_zero, hu] at b
      exact (a.rate t).unique b
    -- The state `φ' t` of the universe has the answer "no" at the reading `t`, just as the state zero.
    choose ψ hψ using fun r' => r.onto r' (F r' (φ' t)) (s.twice r' (φ' t))
    have h := law (φ' t) ψ (fun r' => (hψ r').symm) t
    have h0 := law 0 (fun _ => 0) (fun r' => by rw [map_zero, map_zero]) t
    have z : ψ t = 0 := (P t).injective (by rw [hψ, map_zero]; exact a.none t)
    have G0 : G t 0 = 0 := h0.unique (hasDerivAt_const t 0)
    rw [z, G0] at h
    have d := (hasDerivAt_const t u).inner ℂ h
    rw [inner_zero_left, inner_zero_right, add_zero] at d
    have e : (fun r' => ⟪u, ψ r'⟫_ℂ) = fun r' => ⟪P r' u, φ' t⟫_ℂ := funext fun r' => by rw [← (P r').inner_map_map, hψ, ← s.both]; exact congrArg (fun y => ⟪y, φ' t⟫_ℂ) (r.on r' u)
    have d' := (a.rate t).inner ℂ (hasDerivAt_const t (φ' t))
    rw [inner_zero_right, zero_add, ← e] at d'
    rw [← same]
    exact inner_self_eq_zero.mp (d'.unique d)
  ext x
  have a := product s (s.rate x t)
  have b : (fun r => F r (F r x)) = fun r => F r x := funext fun r => s.twice r x
  rw [b] at a
  have c := (s.rate x t).unique a
  rw [half, zero_add] at c
  have sy : ∀ x y, ⟪F' t x, y⟫_ℂ = ⟪x, F' t y⟫_ℂ := fun x y => by
    have a := (s.rate x t).inner ℂ (hasDerivAt_const t y)
    have b := (hasDerivAt_const t x).inner ℂ (s.rate y t)
    rw [inner_zero_right, zero_add] at a
    rw [inner_zero_left, add_zero] at b
    simp only [s.both] at a
    exact a.unique b
  have : ⟪F' t x, F' t x⟫_ℂ = 0 := by
    conv_lhs => rw [c, s.both, c, s.twice, ← c, ← s.both, ← sy, half, inner_zero_left]
  exact inner_self_eq_zero.mp this

#print axioms product
#print axioms middle
#print axioms carry
#print axioms history
#print axioms lawless
end Gradual
