import Concur

/- How many questions tell time? Not only is there one near every question. Take any question, and add any amount of one fixed question to it. For all amounts but countably many the sum tells time. So if the amount is left to chance, the sum tells time for sure. -/
namespace Chance
open Typical Untold Bare Beats Matrix Filter Boundless Enough Concur
open scoped InnerProductSpace Topology

section lines
variable {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- **Almost all points are in `M`.** There is a direction `d`, and on every straight line in this direction all points but countably many are in `M`. -/
def Sure (M : Set X) : Prop := ∃ d : X, ∀ c : X, {ε : ℝ | c + (ε : ℂ) • d ∉ M}.Countable

theorem Sure.mono {M N : Set X} (h : Sure M) (s : M ⊆ N) : Sure N := by
  obtain ⟨d, h⟩ := h
  exact ⟨d, fun c => (h c).mono fun ε q q' => q (s q')⟩

/-- An amount left to chance is good with certainty. -/
theorem Sure.certain {M : Set X} (h : Sure M) : ∃ d : X, ∀ c : X, MeasureTheory.volume {ε : ℝ | c + (ε : ℂ) • d ∉ M} = 0 := by
  obtain ⟨d, h⟩ := h
  exact ⟨d, fun c => (h c).measure_zero _⟩

/-- Then there is a point of `M` near every point. -/
theorem Sure.dense [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℂ X] {M : Set X} (h : Sure M) : Dense M := fun c => by
  obtain ⟨d, h⟩ := h
  refine mem_closure_iff_nhds.mpr fun O hO => ?_
  have t : Continuous fun ε : ℝ => c + (ε : ℂ) • d := continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have O' : (fun ε : ℝ => c + (ε : ℂ) • d) ⁻¹' O ∈ 𝓝 (0 : ℝ) := t.continuousAt.preimage_mem_nhds (by simpa using hO)
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.mp O'
  by_contra n
  have co : (Metric.ball (0 : ℝ) δ).Countable := (h c).mono fun ε hε q => n ⟨_, hδ hε, q⟩
  rw [Real.ball_eq_Ioo] at co
  have := Cardinal.mk_Ioo_real (show 0 - δ < 0 + δ by linarith)
  have l := Cardinal.le_aleph0_iff_set_countable.mpr co
  rw [this] at l
  exact absurd l (not_le.mpr Cardinal.aleph0_lt_continuum)

/-- Let a property not depend on the scale. If it holds on a line through `d` for all but countably many points, it does so on the line through any point in the direction `d`. -/
theorem turn {P : X → Prop} (scale : ∀ x (z : ℝ), z ≠ 0 → P x → P ((z : ℂ) • x)) {c d : X} (h : {δ : ℝ | ¬P (d + (δ : ℂ) • c)}.Countable) : {ε : ℝ | ¬P (c + (ε : ℂ) • d)}.Countable := by
  refine ((h.image fun δ => δ⁻¹).union (Set.countable_singleton 0)).mono fun ε hε => ?_
  by_cases e0 : ε = 0
  · exact Or.inr e0
  refine Or.inl ⟨ε⁻¹, fun q => hε ?_, inv_inv ε⟩
  have := scale _ ε e0 q
  rwa [smul_add, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ e0, Complex.ofReal_one, one_smul, add_comm] at this

end lines

section numbers
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem turn_scale (G M : Matrix n n ℂ) (v : n → ℂ) (a b e : ℂ) (i j : n) : Boundless.turn (a • G) (b • M) (e • v) i j = (a ^ (Fintype.card n - 1)) ^ 3 * b * e ^ 2 * Boundless.turn G M v i j := by
  have s : Boundless.state (a • G) (e • v) = (a ^ (Fintype.card n - 1) * e) • Boundless.state G v := by
    unfold Boundless.state; rw [adjugate_smul, smul_mulVec, mulVec_smul, smul_smul]
  have r : speed (a • G) (b • M) (e • v) = (a ^ (Fintype.card n - 1) * b * (a ^ (Fintype.card n - 1) * e)) • speed G M v := by
    unfold speed; rw [s, adjugate_smul, smul_mulVec, smul_mulVec, mulVec_smul, mulVec_smul, mulVec_smul, smul_smul, smul_smul]
  unfold Boundless.turn
  rw [s, r]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem done_scale (A : ℝ → Matrix n n ℂ) (a : ℂ) (s t : ℝ) : done (fun s => a • A s) s t = (a ^ (Fintype.card n - 1) * a) ^ 3 • done A s t := by
  unfold done
  simp only [adjugate_smul, smul_mul_smul_comm]
  congr 1; ring

end numbers

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ} {n m k : ℕ}

theorem real_ne {z : ℝ} (z0 : z ≠ 0) : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z0

theorem sees_scale {c : Fin n → D} (s : Sees ι H ψ c) {z : ℝ} (z0 : z ≠ 0) : Sees ι H ψ ((z : ℂ) • c) := by
  have g : gram ((z : ℂ) • c) = ((z : ℂ) * z) • gram c := by
    ext i j
    show ⟪(z : ℂ) • c i, (z : ℂ) • c j⟫_ℂ = (z : ℂ) * z * ⟪c i, c j⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, mul_assoc]
  have e : mean ι H ((z : ℂ) • c) = ((z : ℂ) * z) • mean ι H c := by
    ext i j
    show ⟪ι ((z : ℂ) • c i), H ((z : ℂ) • c j)⟫_ℂ = (z : ℂ) * z * ⟪ι (c i), H (c j)⟫_ℂ
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, mul_assoc]
  have p : part ψ ((z : ℂ) • c) = (z : ℂ) • part ψ c := funext fun i => by
    show starRingEnd ℂ (ψ ((z : ℂ) • c i)) = (z : ℂ) * starRingEnd ℂ (ψ (c i))
    rw [map_smul, smul_eq_mul, map_mul, Complex.conj_ofReal]
  have z1 := real_ne z0
  obtain ⟨d, i, j, t⟩ := s
  refine ⟨?_, i, j, ?_⟩
  · rw [g, det_smul]; exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero z1 z1)) d
  · rw [g, e, p, turn_scale]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (mul_ne_zero z1 z1))) (mul_ne_zero z1 z1)) (pow_ne_zero _ z1)) t

theorem good_scale {c : Fin (n + 1) → D} (g : Good 0 (products V ι c)) {z : ℝ} (z0 : z ≠ 0) : Good 0 (products V ι ((z : ℂ) • c)) := by
  have z1 := real_ne z0
  have e : products V ι ((z : ℂ) • c) = fun s => ((z : ℂ) * z) • products V ι c s := funext fun s => by
    ext i j
    show ⟪ι ((z : ℂ) • c i), V s (ι ((z : ℂ) • c j))⟫_ℂ = (z : ℂ) * z * ⟪ι (c i), V s (ι (c j))⟫_ℂ
    rw [map_smul, map_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, mul_assoc]
  intro W com W0
  refine g W (fun s t => ?_) W0
  have := com s t
  rw [e, done_scale, mul_smul_comm, smul_mul_assoc] at this
  have q : (((z : ℂ) * z) ^ (Fintype.card (Fin (n + 1)) - 1) * ((z : ℂ) * z)) ^ 3 ≠ 0 := pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (mul_ne_zero z1 z1)) (mul_ne_zero z1 z1))
  exact smul_right_injective _ q this

/-- A question does not depend on the scale of its "yes" states. -/
theorem asked_scale (c : Fin n → D) {z : ℝ} (z0 : z ≠ 0) : asked V ι ((z : ℂ) • c) = asked V ι c := by
  have y : Yes ((z : ℂ) • c) = Yes c := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      have := Submodule.smul_mem (Yes ((z : ℂ) • c)) ((z : ℂ)⁻¹) (Submodule.subset_span ⟨i, rfl⟩)
      rwa [Pi.smul_apply, smul_smul, inv_mul_cancel₀ (real_ne z0), one_smul] at this
  have r : LinearMap.range (put ι ((z : ℂ) • c)).toLinearMap = LinearMap.range (put ι c).toLinearMap := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨⟨u, y ▸ u.2⟩, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨⟨u, y.symm ▸ u.2⟩, rfl⟩
  have p : ∀ (K K' : Submodule ℂ J) [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection], K = K' → ∀ x, K.starProjection x = K'.starProjection x := by
    intro K K' _ _ h x; subst h; rfl
  funext t
  ext x
  show V t ((LinearMap.range (put ι ((z : ℂ) • c)).toLinearMap).starProjection (V (-t) x)) = V t ((LinearMap.range (put ι c).toLinearMap).starProjection (V (-t) x))
  rw [p _ _ r]

variable (w : World V ι U H ψ)
include w

/-- On every line in the direction of a question that does not come back, all but countably many do not come back. -/
theorem far_line {d : Fin n → D} (f : Far V ι d) (c : Fin n → D) : {ε : ℝ | ¬Far V ι (c + (ε : ℂ) • d)}.Countable := by
  refine (Set.countable_iUnion fun i => AllOrNone.few w (ι (d i)) (ι (c i))).mono fun ε hε => ?_
  obtain ⟨s, inf, hs⟩ := AllOrNone.returns w hε
  obtain ⟨i, hi⟩ : ∃ i, ι (d i) ∉ AllOrNone.Along V s := by
    by_contra n
    push_neg at n
    exact AllOrNone.not_far w inf n f
  exact Set.mem_iUnion.mpr ⟨i, s, by have := hs i; simpa only [Pi.add_apply, Pi.smul_apply, map_add, map_smul] using this, hi⟩

/-- The size of the product of the two questions is not the same for all readings. -/
def Two (V : ℝ → J →ₗᵢ[ℂ] J) (ι : D →ₗᵢ[ℂ] J) (c : Fin n → D) (c' : Fin m → D) : Prop := ∃ t, ‖asked V ι c t ∘L asked V ι c' 0‖ ≠ ‖asked V ι c 0 ∘L asked V ι c' 0‖

/-- Near every place there is one from which on every line all but finitely many pairs of questions are like this. -/
theorem tie {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] {x : D} (hx : Away V ι x) (n0 : 0 < n) (le : n ≤ m) (F : X →L[ℂ] Fin n → D) (F' : X →L[ℂ] Fin m → D)
    (onto : ∀ c c', ∃ q, F q = c ∧ F' q = c') : ∃ O : Set X, IsOpen O ∧ Dense O ∧ ∀ d ∈ O, ∀ c, {δ : ℝ | ¬‖asked V ι (F (d + (δ : ℂ) • c)) 1 ∘L asked V ι (F' (d + (δ : ℂ) • c)) 0‖ ≠ ‖asked V ι (F (d + (δ : ℂ) • c)) 0 ∘L asked V ι (F' (d + (δ : ℂ) • c)) 0‖}.Finite := by
  let at_ : ∀ {n : ℕ}, ℝ → (X →L[ℂ] Fin n → D) → X →L[ℂ] Fin n → J := fun t F => ContinuousLinearMap.pi fun i => (V t).toContinuousLinearMap ∘L ι.toContinuousLinearMap ∘L ContinuousLinearMap.proj i ∘L F
  obtain ⟨q, h, h'⟩ := onto (fun i => U ((2 * i : ℕ) : ℝ) x) fun j => U ((2 * j : ℕ) : ℝ) x
  have t := steps w hx le
  rw [← h, ← h'] at t
  obtain ⟨op, de⟩ := wide (at_ 1 F) (at_ 0 F) (at_ 0 F') t
  refine ⟨_, op, de, fun d hd c => ?_⟩
  obtain ⟨p, hp⟩ := line (at_ 1 F d) (at_ 1 F c) (at_ 0 F d) (at_ 0 F c) (at_ 0 F' d) (at_ 0 F' c)
  have p0 : p ≠ 0 := fun h => hd (by
    have := hp 0
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at this
    rw [← this, h, Polynomial.eval_zero])
  refine ((p.roots.toFinset.finite_toSet).preimage (Complex.ofReal_injective.injOn)).subset fun z hz => ?_
  have : p.eval (z : ℂ) = 0 := by
    by_contra n
    rw [hp, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← map_add] at n
    exact hz (differ (of w (F (d + (z : ℂ) • c)) 1) (of w (F (d + (z : ℂ) • c)) 0) (of w (F' (d + (z : ℂ) • c)) 0) n0 (same _ _ _) n)
  simpa [p0] using this

/-- The same for two questions of any size, at some reading. -/
theorem ties {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] {x : D} (hx : Away V ι x) (n0 : 0 < n) (m0 : 0 < m) (F : X →L[ℂ] Fin n → D) (F' : X →L[ℂ] Fin m → D)
    (onto : ∀ c c', ∃ q, F q = c ∧ F' q = c') : ∃ O : Set X, IsOpen O ∧ Dense O ∧ ∀ d ∈ O, ∀ c, {δ : ℝ | ¬Two V ι (F (d + (δ : ℂ) • c)) (F' (d + (δ : ℂ) • c))}.Finite := by
  rcases le_total n m with le | le
  · obtain ⟨O, op, de, h⟩ := tie w hx n0 le F F' onto
    exact ⟨O, op, de, fun d hd c => (h d hd c).subset fun δ q q' => q ⟨1, q'⟩⟩
  · obtain ⟨O, op, de, h⟩ := tie w hx m0 le F' F fun c c' => (onto c' c).imp fun _ h => h.symm
    refine ⟨O, op, de, fun d hd c => (h d hd c).subset fun δ q q' => q ⟨0 - 1, ?_⟩⟩
    generalize d + (δ : ℂ) • c = q at q'
    rwa [flip (of w (F' q) 1) (of w (F q) 0), flip (of w (F' q) 0) (of w (F q) 0), Common.mixed w (F q) (F' q) 0 1] at q'

/-- **Almost all questions.** Take any universe with an energy operator, in any state that never changes, and let one state of the universe never come back. Take finitely many questions, each with two or more "yes" states. Add to them any
    amount of some fixed questions. For all amounts but countably many each of the sums tells time and law, and any two of them share one time. -/
theorem many (dense : DenseRange ι) (state : Decided.State ψ) {x : D} (hx : Away V ι x) {S : Type*} [Fintype S] (k : S → ℕ) :
    Sure {q : ∀ s, Fin (k s + 2) → D | (∀ s, Tells V ι ψ (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime V ι (q s) (q s')} := by
  classical
  have far : Far V ι (fun _ : Fin 1 => x) := by
    by_contra n
    obtain ⟨s, inf, hs⟩ := AllOrNone.returns w n
    exact hx s inf (hs 0)
  -- Questions that see change, leave only numbers free and do not come back.
  have each : ∀ s, Dense {c : Fin (k s + 2) → D | (Sees ι H ψ c ∧ Good 0 (products V ι c)) ∧ Far V ι c} := fun s => by
    obtain ⟨a, ha⟩ := found w far (k s + 1)
    obtain ⟨b, hb⟩ := Decided.change w dense state far (k s)
    refine Decided.mix w far (almost ha hb).1 fun c hc d => ?_
    refine ((Decided.sees hc.1 d).union (Decided.leaves hc.2 d)).countable.mono fun ε hε => ?_
    by_contra n
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at n
    exact hε n
  have two : ∀ p : S × S, ∃ O : Set (∀ s, Fin (k s + 2) → D), IsOpen O ∧ Dense O ∧ ∀ d ∈ O, p.1 ≠ p.2 → ∀ c : ∀ s, Fin (k s + 2) → D, {δ : ℝ | ¬Two V ι ((d + (δ : ℂ) • c) p.1) ((d + (δ : ℂ) • c) p.2)}.Finite := fun p => by
    by_cases ne : p.1 = p.2
    · exact ⟨Set.univ, isOpen_univ, dense_univ, fun _ _ h => absurd ne h⟩
    · obtain ⟨O, op, de, h⟩ := ties w hx (Nat.succ_pos (k p.1 + 1)) (Nat.succ_pos (k p.2 + 1)) (ContinuousLinearMap.proj (R := ℂ) (φ := fun s => Fin (k s + 2) → D) p.1) (ContinuousLinearMap.proj p.2) fun (c : Fin (k p.1 + 2) → D) (c' : Fin (k p.2 + 2) → D) => by
        let z : ∀ s, Fin (k s + 2) → D := fun _ _ => 0
        refine ⟨Function.update (Function.update z p.2 c') p.1 c, Function.update_self (β := fun s => Fin (k s + 2) → D) p.1 c _, ?_⟩
        show Function.update (Function.update z p.2 c') p.1 c p.2 = c'
        rw [Function.update_of_ne (Ne.symm ne), Function.update_self]
      exact ⟨O, op, de, fun d hd _ c => h d hd c⟩
  choose O op de h using two
  have all : ∀ A : Finset (S × S), IsOpen (⋂ p ∈ A, O p) ∧ Dense (⋂ p ∈ A, O p) := fun A => by
    induction A using Finset.induction_on with
    | empty => simp
    | insert p A _ i =>
      rw [Finset.set_biInter_insert]
      exact ⟨(op p).inter i.1, (de p).inter_of_isOpen_left i.2 (op p)⟩
  obtain ⟨d, h₁, h₂⟩ := ((dense_pi Set.univ fun s _ => each s).inter_of_isOpen_right (all Finset.univ).2 (all Finset.univ).1).nonempty
  refine ⟨d, fun c => ?_⟩
  have good : ∀ s, (Sees ι H ψ (d s) ∧ Good 0 (products V ι (d s))) ∧ Far V ι (d s) := fun s => h₁ s (Set.mem_univ s)
  have b₁ : ∀ s, {ε : ℝ | ¬Sees ι H ψ (c s + (ε : ℂ) • d s)}.Countable := fun s => turn (P := Sees ι H ψ) (fun _ _ z0 q => sees_scale q z0) (Decided.sees (good s).1.1 (c s)).countable
  have b₂ : ∀ s, {ε : ℝ | ¬Good 0 (products V ι (c s + (ε : ℂ) • d s))}.Countable := fun s => turn (P := fun q => Good 0 (products V ι q)) (fun _ _ z0 q => good_scale q z0) (Decided.leaves (good s).1.2 (c s)).countable
  have b₃ := fun s => far_line w (good s).2 (c s)
  have b₄ : ∀ p : S × S, {ε : ℝ | ¬(p.1 ≠ p.2 → Two V ι ((c + (ε : ℂ) • d) p.1) ((c + (ε : ℂ) • d) p.2))}.Countable := fun p => by
    by_cases ne : p.1 = p.2
    · refine Set.countable_empty.mono fun ε hε => hε fun q => absurd ne q
    · refine (turn (P := fun q : ∀ s, Fin (k s + 2) → D => Two V ι (q p.1) (q p.2)) (fun q z z0 t => ?_) (h p d (Set.mem_iInter₂.mp h₂ p (Finset.mem_univ p)) ne c).countable).mono fun ε hε q => hε fun _ => q
      show Two V ι ((z : ℂ) • q p.1) ((z : ℂ) • q p.2)
      unfold Two; rw [asked_scale _ z0, asked_scale _ z0]; exact t
  refine ((Set.countable_iUnion fun s => ((b₁ s).union (b₂ s)).union (b₃ s)).union (Set.countable_iUnion b₄)).mono fun ε hε => ?_
  by_contra n
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_not] at n
  have t : ∀ s, Tells V ι ψ ((c + (ε : ℂ) • d) s) := fun s => tells w (n.1 s).2 (n.1 s).1.1 (n.1 s).1.2
  exact hε ⟨t, fun s s' ne => (Jointly.exactly w (back w (t s)) (back w (t s'))).mpr (n.2 (s, s') ne)⟩

/-- **When does time come out of almost all questions, for ever?** If and only if at least one state of the universe never comes back. -/
theorem exactly (dense : DenseRange ι) (state : Decided.State ψ) : (∃ x : D, Away V ι x) ↔ ∀ k, Sure {c : Fin (k + 2) → D | Tells V ι ψ c} := by
  refine ⟨fun ⟨x, hx⟩ k => ?_, fun h => (Beats.exactly w dense state).mpr fun k => (h k).dense⟩
  obtain ⟨d, h⟩ := many w dense state hx fun _ : Unit => k
  refine ⟨d (), fun c => (h fun _ => c).mono fun ε q => ?_⟩
  exact fun q' => q (q'.1 ())

#print axioms Sure.certain
#print axioms Sure.dense
#print axioms many
#print axioms exactly
end Chance
