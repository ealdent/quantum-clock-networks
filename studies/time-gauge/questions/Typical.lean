import Always
import Boundless
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/- The results put together. Given are a universe with infinitely many states, an energy operator and a state that never changes. Nothing is said about a clock, about a rest or about time. Take a question at random. Does
   it see a rest that changes in time by Schrödinger's equation? -/
namespace Typical
open Carried Lawful Averaged Always Boundless NormedSpace Filter
open scoped InnerProductSpace Topology

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- A universe. `V t` is the symmetry made by the energy operator `H`, which is defined on the states `D`. The state of the universe is known by its products `ψ x` with these states, and the symmetry does not change it. -/
structure World (V : ℝ → J →ₗᵢ[ℂ] J) (ι : D →ₗᵢ[ℂ] J) (U : ℝ → D → D) (H : D →ₗ[ℂ] J) (ψ : D →ₗ[ℂ] ℂ) : Prop where
  none : ∀ x, V 0 x = x
  add : ∀ s t x, V (s + t) x = V s (V t x)
  cont : ∀ x, Continuous fun t => V t x
  energy : ∀ x, HasDerivAt (fun t => V t (ι x)) (-Complex.I • H x) 0
  stays : ∀ t x, ι (U t x) = V t (ι x)
  still : ∀ t x, ψ (U t x) = ψ x

variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ} {k : ℕ}

/-- One question of any kind, whose "yes" states `e v` lie in the domain of the energy. If `φ₀` holds what the state of the universe says at the reading `0`, there is a history that begins with it. -/
theorem core {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S] (w : World V ι U H ψ) (e : S →ₗᵢ[ℂ] D) {E : ℝ → J →ₗ[ℂ] J} (q : Asks E) (m : Moves E V) (yes : ∀ u, E 0 (ι (e u)) = ι (e u))
    (onto : ∀ x, E 0 x = x → ∃ u, ι (e u) = x) {φ₀ : S} (rep : ∀ v, ⟪φ₀, v⟫_ℂ = ψ (e v)) :
    ∃ (P : ℝ → S →ₗᵢ[ℂ] J) (h : S →L[ℂ] S) (φ : ℝ → S) (p : ℝ → S → D), Rule E Set.univ P ∧ (∀ u, P 0 u = ι (e u)) ∧ (∀ u v, ⟪h u, v⟫_ℂ = -⟪u, h v⟫_ℂ) ∧ (∀ t v, ι (p t v) = P t v ∧ ⟪φ t, v⟫_ℂ = ψ (p t v)) ∧
      (∀ t, HasDerivAt φ (h (φ t)) t) ∧ φ 0 = φ₀ ∧ ((∃ z : ℝ → ℂ, ∀ t, φ t = z t • φ 0) → ∃ k : ℂ, ∀ v, ⟪ι (e v), H (e φ₀)⟫_ℂ = k * ⟪v, φ₀⟫_ℂ) := by
  let e' : S →ₗᵢ[ℂ] J := ι.comp e
  have rate : ∀ u, HasDerivAt (fun t => V t (e' u)) (-Complex.I • H (e u)) 0 := fun u => w.energy (e u)
  obtain ⟨h, mean, skew⟩ := energy (c := e') q m yes onto rate
  have en : Energy E V e' Set.univ (fun u => -Complex.I • H (e u)) h (evolve skew) :=
    { dense := dense_univ, yes := yes, onto := onto, whole := fun u _ => rate u, mean := fun u _ => mean u
      rest := fun u _ => by have := flow h u 0; rwa [zero_smul, exp_zero] at this
      stays := fun _ _ _ => Set.mem_univ _
      none := fun u => by show exp ℝ ((0 : ℝ) • h) u = u; rw [zero_smul, exp_zero]; rfl
      add := fun s t u => flow_add h s t u }
  have start : exp ℝ ((0 : ℝ) • h) φ₀ = φ₀ := by rw [zero_smul, exp_zero]; rfl
  refine ⟨_, h, fun t => exp ℝ (t • h) φ₀, fun t v => U t (e (exp ℝ (-t • h) v)), rule m w.cont en, fun u => ?_, skew, fun t v => ⟨w.stays _ _, ?_⟩, fun t => flow h φ₀ t, start, ?_⟩
  · simp only [LinearIsometry.coe_comp, Function.comp_apply, neg_zero, w.none, en.none]; rfl
  · rw [w.still, ← rep]
    have := (evolve skew t).inner_map_map φ₀ (exp ℝ (-t • h) v)
    rw [← this]
    show ⟪exp ℝ (t • h) φ₀, v⟫_ℂ = ⟪exp ℝ (t • h) φ₀, exp ℝ (t • h) (exp ℝ (-t • h) v)⟫_ℂ
    rw [← flow_add, add_neg_cancel, zero_smul, exp_zero]; rfl
  · rintro ⟨z, hz⟩
    simp only [start] at hz
    by_cases o : φ₀ = 0
    · exact ⟨0, fun v => by rw [o]; simp⟩
    have n0 : ⟪φ₀, φ₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr o
    have a := flow h φ₀ 0
    simp only [start] at a
    have b := ((hasDerivAt_const (0 : ℝ) φ₀).inner ℂ a).mul_const (⟪φ₀, φ₀⟫_ℂ)⁻¹
    rw [inner_zero_left, add_zero] at b
    have zz : HasDerivAt z (⟪φ₀, h φ₀⟫_ℂ * (⟪φ₀, φ₀⟫_ℂ)⁻¹) 0 := b.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      show z t = ⟪φ₀, exp ℝ (t • h) φ₀⟫_ℂ * (⟪φ₀, φ₀⟫_ℂ)⁻¹
      rw [hz, inner_smul_right, mul_assoc, mul_inv_cancel₀ n0, mul_one])
    have eig : h φ₀ = (⟪φ₀, h φ₀⟫_ℂ * (⟪φ₀, φ₀⟫_ℂ)⁻¹) • φ₀ := a.unique ((zz.smul_const φ₀).congr_of_eventuallyEq (Eventually.of_forall hz))
    generalize ⟪φ₀, h φ₀⟫_ℂ * (⟪φ₀, φ₀⟫_ℂ)⁻¹ = ζ at eig
    refine ⟨Complex.I * ζ, fun v => ?_⟩
    have x : ⟪ι (e v), -Complex.I • H (e φ₀)⟫_ℂ = ζ * ⟪v, φ₀⟫_ℂ := by
      have := q.both 0 (e' v) (-Complex.I • H (e φ₀))
      rw [show E 0 (e' v) = e' v from yes v, mean, e'.inner_map_map, eig] at this
      exact this.trans (inner_smul_right _ _ _)
    rw [inner_smul_right] at x
    linear_combination Complex.I * x + ⟪ι (e v), H (e φ₀)⟫_ℂ * Complex.I_mul_I

/-- The "yes" states of the question that is given by the states `c i`, and the question, moved by the symmetry. -/
abbrev Yes (c : Fin k → D) : Submodule ℂ D := Submodule.span ℂ (Set.range c)

noncomputable def put (ι : D →ₗᵢ[ℂ] J) (c : Fin k → D) : Yes c →ₗᵢ[ℂ] J := ι.comp (Yes c).subtypeₗᵢ

instance (c : Fin k → D) : FiniteDimensional ℂ (Yes c) := FiniteDimensional.span_of_finite ℂ (Set.finite_range c)

noncomputable def ask (V : ℝ → J →ₗᵢ[ℂ] J) (ι : D →ₗᵢ[ℂ] J) (c : Fin k → D) (t : ℝ) : J →ₗ[ℂ] J :=
  (V t).toLinearMap ∘ₗ ((LinearMap.range (put ι c).toLinearMap).starProjection : J →ₗ[ℂ] J) ∘ₗ (V (-t)).toLinearMap

/-- **What the question `c` sees.** There are a rule `P` that compares the rest at different readings, made of the questions alone, an energy `h` of the rest, and a history `φ` that holds all that the state of the universe
    says at each reading. The history obeys Schrödinger's equation, and it is not one state for ever. -/
def Time (V : ℝ → J →ₗᵢ[ℂ] J) (ι : D →ₗᵢ[ℂ] J) (ψ : D →ₗ[ℂ] ℂ) (c : Fin k → D) : Prop :=
  LinearIndependent ℂ c ∧ ∃ (P : ℝ → Yes c →ₗᵢ[ℂ] J) (h : Yes c →L[ℂ] Yes c) (φ : ℝ → Yes c) (p : ℝ → Yes c → D),
    Rule (ask V ι c) Set.univ P ∧ (∀ u, P 0 u = ι u) ∧ (∀ u v, ⟪h u, v⟫_ℂ = -⟪u, h v⟫_ℂ) ∧ (∀ t v, ι (p t v) = P t v ∧ ⟪φ t, v⟫_ℂ = ψ (p t v)) ∧
      (∀ t, HasDerivAt φ (h (φ t)) t) ∧ ¬∃ z : ℝ → ℂ, ∀ t, φ t = z t • φ 0

theorem independent {c : Fin k → D} (d : (gram c).det ≠ 0) : LinearIndependent ℂ c := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have : Matrix.mulVec (gram c) a = 0 := funext fun i => by
    have : Matrix.mulVec (gram c) a i = ⟪c i, ∑ j, a j • c j⟫_ℂ := by
      rw [inner_sum]; simp only [inner_smul_right, Matrix.mulVec, dotProduct, gram, Matrix.of_apply, mul_comm]
    rw [this, ha, inner_zero_right]; rfl
  by_contra q
  push_neg at q
  obtain ⟨i, hi⟩ := q
  exact d (Matrix.exists_mulVec_eq_zero_iff.mp ⟨a, fun z => hi (congrFun z i), this⟩)

/-- A question that sees change sees time. -/
theorem time (w : World V ι U H ψ) {c : Fin k → D} (s : Sees ι H ψ c) : Time V ι ψ c := by
  have d := s.1
  let K := LinearMap.range (put ι c).toLinearMap
  have back : ∀ t x, V (-t) (V t x) = x := fun t x => by rw [← w.add, neg_add_cancel, w.none]
  have fw : ∀ t x, V t (V (-t) x) = x := fun t x => by rw [← w.add, add_neg_cancel, w.none]
  have hE : ∀ t x, ask V ι c t x = V t (K.starProjection (V (-t) x)) := fun _ _ => rfl
  have adj : ∀ t x y, ⟪V t x, y⟫_ℂ = ⟪x, V (-t) y⟫_ℂ := fun t x y => by rw [← (V t).inner_map_map x, fw]
  have sy : ∀ x y, ⟪K.starProjection x, y⟫_ℂ = ⟪x, K.starProjection y⟫_ℂ := fun x y => K.starProjection_isSymmetric x y
  have E0 : ∀ x, ask V ι c 0 x = K.starProjection x := fun x => by rw [hE, neg_zero, w.none, w.none]
  have q : Asks (ask V ι c) := ⟨fun t x => by rw [hE t (ask V ι c t x), hE, back, Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)], fun t x y => by
    rw [hE, hE, adj, sy, adj, neg_neg]⟩
  have m : Moves (ask V ι c) V := ⟨w.none, w.add, fun t s x => by
    have : V (-(s + t)) (V t x) = V (-s) x := by rw [← w.add, show -(s + t) + t = -s by ring]
    rw [hE, hE, this, add_comm s t, w.add]⟩
  have yes : ∀ u : Yes c, ask V ι c 0 (ι ((Yes c).subtypeₗᵢ u)) = ι ((Yes c).subtypeₗᵢ u) := fun u => by rw [E0]; exact Submodule.starProjection_eq_self_iff.mpr ⟨u, rfl⟩
  have onto : ∀ x, ask V ι c 0 x = x → ∃ u : Yes c, ι ((Yes c).subtypeₗᵢ u) = x := fun x hx => by rw [E0] at hx; exact Submodule.starProjection_eq_self_iff.mp hx
  have : CompleteSpace (Yes c) := FiniteDimensional.complete ℂ _
  -- The state of the rest at the reading `0`.
  let f : D := ((gram c).det)⁻¹ • rest ψ c
  have mem : f ∈ Yes c := Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have rep : ∀ v : Yes c, ⟪(⟨f, mem⟩ : Yes c), v⟫_ℂ = ψ ((Yes c).subtypeₗᵢ v) := by
    have le : Yes c ≤ LinearMap.ker (innerₛₗ ℂ f - ψ) := Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      show ⟪((gram c).det)⁻¹ • rest ψ c, c i⟫_ℂ - ψ (c i) = 0
      rw [inner_smul_left, ← inner_conj_symm (rest ψ c), rest_part, map_mul, Complex.conj_conj, ← mul_assoc, ← map_mul, inv_mul_cancel₀ d, map_one, one_mul, sub_self])
    exact fun v => sub_eq_zero.mp (le v.2)
  have rr : rest ψ c = (gram c).det • f := by
    show rest ψ c = (gram c).det • ((gram c).det)⁻¹ • rest ψ c
    rw [smul_smul, mul_inv_cancel₀ d, one_smul]
  obtain ⟨P, h, φ, p, a₁, a₂, a₃, a₄, a₅, -, a₇⟩ := core w (Yes c).subtypeₗᵢ q m yes onto rep
  refine ⟨independent d, P, h, φ, p, a₁, a₂, a₃, a₄, a₅, fun z => (means c d).mp s ?_⟩
  obtain ⟨κ, hκ⟩ := a₇ z
  refine ⟨κ, fun i => ?_⟩
  have : ⟪ι (c i), H f⟫_ℂ = κ * ⟪c i, f⟫_ℂ := hκ ⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩
  rw [rr, map_smul, inner_smul_right, inner_smul_right, this]; ring

/-- **Time is what almost every question sees.** Take a universe with an energy operator `H` that is not a number, in a state that never changes and has no finite length. Then near every question with finitely many "yes" states, two
    or more, there are questions that see time: they supply a rule that says what is the same state of the rest at different readings, and the rest has a history that obeys Schrödinger's equation and in which it does
    change. On a suitable straight line through any question all but finitely many questions do so. -/
theorem typical (w : World V ι U H ψ) (dense : DenseRange ι) (long : ¬Continuous ψ) (H0 : ∀ μ : ℂ, ∃ x, H x ≠ μ • ι x) (k : ℕ) :
    Dense {c : Fin (k + 2) → D | Time V ι ψ c} ∧ ∀ c₀ : Fin (k + 2) → D, ∃ c₁ : Fin (k + 2) → D, {s : ℝ | ¬Time V ι ψ fun i => c₀ i + (s : ℂ) • (c₁ i - c₀ i)}.Finite := by
  obtain ⟨a, b⟩ := endless dense long H0 k
  refine ⟨a.mono fun c hc => time w hc, fun c₀ => ?_⟩
  obtain ⟨c₁, h⟩ := b c₀
  exact ⟨c₁, h.subset fun s hs q => hs (time w q)⟩

#print axioms core
#print axioms time
#print axioms typical
end Typical
