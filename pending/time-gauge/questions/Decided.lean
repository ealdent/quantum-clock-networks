import AllOrNone
import Suffices
import Levels
import Returns

/- The time and the law together. -/
namespace Decided
open Typical Untold Filter Boundless Bare Enough
open scoped InnerProductSpace Topology

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ} {k : ℕ}

variable (w : World V ι U H ψ)
include w

/-- Let a property hold for a dense set of questions, and on every straight line through such a question for all but countably many. If one question does not come back, then near every question there is one that has the property and does not
    come back. -/
theorem mix {m : ℕ} {f : Fin m → D} (far : Far V ι f) {A : Set (Fin (k + 1) → D)} (de : Dense A) (li : ∀ c ∈ A, ∀ d : Fin (k + 1) → D, {ε : ℝ | ¬(fun i => c i + (ε : ℂ) • d i) ∈ A}.Countable) : Dense {c | c ∈ A ∧ Far V ι c} := by
  obtain ⟨-, d, cnt⟩ := AllOrNone.spread w far k
  refine fun c => mem_closure_iff_nhds.mpr fun O hO => ?_
  -- First a question with the property, then a small step to one that does not come back.
  obtain ⟨O', hO', op, hc⟩ := mem_nhds_iff.mp hO
  obtain ⟨c', hc', a'⟩ := mem_closure_iff.mp (de c) O' op hc
  have bad := (cnt c').union (li c' a' d)
  have t : Continuous fun ε : ℝ => fun i => c' i + (ε : ℂ) • d i := by fun_prop
  have O'' : (fun ε : ℝ => fun i => c' i + (ε : ℂ) • d i) ⁻¹' O' ∈ 𝓝 (0 : ℝ) := t.continuousAt.preimage_mem_nhds (op.mem_nhds (by simpa using hc'))
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.mp O''
  obtain ⟨ε, hε, n⟩ : ∃ ε ∈ Metric.ball (0 : ℝ) δ, ε ∉ {ε : ℝ | ¬Far V ι fun i => c' i + (ε : ℂ) • d i} ∪ {ε : ℝ | ¬(fun i => c' i + (ε : ℂ) • d i) ∈ A} := by
    by_contra n
    push_neg at n
    have co : (Metric.ball (0 : ℝ) δ).Countable := bad.mono fun ε hε => n ε hε
    rw [Real.ball_eq_Ioo] at co
    have := Cardinal.mk_Ioo_real (show 0 - δ < 0 + δ by linarith)
    have l := Cardinal.le_aleph0_iff_set_countable.mpr co
    rw [this] at l
    exact absurd l (not_le.mpr Cardinal.aleph0_lt_continuum)
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at n
  exact ⟨_, hO' (hδ hε), n.2, n.1⟩

omit [CompleteSpace J] w in
/-- If a question sees change, so do all but finitely many on a straight line through it. -/
theorem sees {c : Fin (k + 1) → D} (s : Sees ι H ψ c) (d : Fin (k + 1) → D) : {ε : ℝ | ¬Sees ι H ψ fun i => c i + (ε : ℂ) • d i}.Finite := by
  have flip : ∀ ε : ℝ, (fun i => (c i + d i) + (ε : ℂ) • (c i - (c i + d i))) = fun i => c i + ((1 - ε : ℝ) : ℂ) • d i := fun ε => funext fun i => by
    push_cast; rw [sub_add_cancel_left, smul_neg, sub_smul, one_smul]; abel
  have s₁ : {ε : ℝ | ¬Sees ι H ψ fun i => c i + ((1 - ε : ℝ) : ℂ) • d i}.Finite := by
    have := Boundless.line s fun i => c i + d i
    simpa only [flip] using this
  refine (s₁.image fun ε => 1 - ε).subset fun ε hε => ⟨1 - ε, ?_, sub_sub_cancel _ _⟩
  show ¬Sees ι H ψ fun i => c i + ((1 - (1 - ε) : ℝ) : ℂ) • d i
  rw [sub_sub_cancel]; exact hε

omit [CompleteSpace J] w in
theorem leaves {c : Fin (k + 1) → D} (g : Good 0 (products V ι c)) (d : Fin (k + 1) → D) : {ε : ℝ | ¬Good 0 (products V ι fun i => c i + (ε : ℂ) • d i)}.Finite := by
  have := Bare.line (V := V) (ι := ι) (c₀ := c) (c₁ := fun i => c i + d i) (x₀ := 0) (by simpa using g)
  simpa only [add_sub_cancel_left] using this

/-- If one question does not come back, one sees change, and one leaves only numbers free, then near every question there is one that tells time and law. These may be three different questions. -/
theorem one_each {m : ℕ} {f : Fin m → D} (far : Far V ι f) {a b : Fin (k + 2) → D} (g : Good 0 (products V ι a)) (s : Sees ι H ψ b) : Dense {c : Fin (k + 2) → D | Tells V ι ψ c} := by
  refine (mix w far (almost g s).1 fun c hc d => ?_).mono fun c hc => tells w hc.2 hc.1.1 hc.1.2
  refine ((sees hc.1 d).union (leaves hc.2 d)).countable.mono fun ε hε => ?_
  by_contra n
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at n
  exact hε n

omit [CompleteSpace J] in
/-- If the energy is a number, every question stays as it is, so it comes back. -/
theorem number (dense : DenseRange ι) {m : ℕ} {f : Fin m → D} (far : Far V ι f) (μ : ℂ) : ∃ x, H x ≠ μ • ι x := by
  by_contra n
  push_neg at n
  refine Returns.sharp w ?_ f (Function.bijective_id (α := ℝ)) _ _ (untold w far (Function.bijective_id (α := ℝ)) fun _ => rfl).1.choose_spec
  refine Dense.mono (fun y hy => ?_) dense
  obtain ⟨x, rfl⟩ := hy
  refine Submodule.subset_span ?_
  by_cases x0 : x = 0
  · exact ⟨0, fun t => by rw [x0, map_zero, map_zero, smul_zero]⟩
  -- The number is real.
  have re : (μ.re : ℂ) = μ := by
    have := Suffices.sym w x x
    rw [n, inner_smul_left, inner_smul_right] at this
    have z : ⟪ι x, ι x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr fun h => x0 (ι.injective (by rw [h, map_zero]))
    exact Complex.conj_eq_iff_re.mp (mul_right_cancel₀ z this).symm
  refine ⟨μ.re, fun t => ?_⟩
  have := Levels.drift w (x := x) (l := μ.re) (ε := 0) (by rw [n, re, sub_self, norm_zero]) t
  rw [zero_mul] at this
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm this (norm_nonneg _)))

/-- **Time: from almost every question, or from none.** Take any universe with an energy operator, in a state that never changes and has no finite length. Either no time fits the bare readings of any question with finitely many "yes"
    states. Or near every question with two or more "yes" states there is one that sees time, and whose bare readings fit this time and no other, up to the zero point, the unit and the direction. -/
theorem time (dense : DenseRange ι) (long : ¬Continuous ψ) :
    (∀ (m : ℕ) (c : Fin m → D) (R : Type) (t : R → ℝ), Function.Bijective t → ¬∃ κ t', Pace.Fits (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t') ∨
      ∀ k, Dense {c : Fin (k + 2) → D | Time V ι ψ c ∧ ∀ (R : Type) (t : R → ℝ), Function.Bijective t → (∃ κ, Pace.Fits (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t) ∧
        ∀ (κ : ℝ) (t' : R → ℝ), Pace.Fits (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t' → ∃ a s : ℝ, s ≠ 0 ∧ ∀ r, t' r = a + s * t r} := by
  by_cases h : ∃ (m : ℕ) (c : Fin m → D), Far V ι c
  · obtain ⟨m, f, far⟩ := h
    exact Or.inr fun k => (mix w far (endless dense long (number w dense far) k).1 fun c hc d => (sees hc d).countable).mono fun c hc => ⟨Typical.time w hc.1, fun R t bij => untold w hc.2 bij fun _ => rfl⟩
  · push_neg at h
    exact Or.inl fun m c R t bij q => h m c ((Criterion.exactly w c bij).mp q)

/-- **Time and law: from almost every question, or from none.** Take any universe whose energy takes infinitely many values, in a state that never changes and has no finite length. Either no time fits the bare readings of any question with
    finitely many "yes" states. Or near every question with two or more "yes" states there is one that tells time and law. -/
theorem all_or_none (dense : DenseRange ι) (long : ¬Continuous ψ) (inf : {l | Levels.Level ι H l}.Infinite) :
    (∀ (m : ℕ) (c : Fin m → D) (R : Type) (t : R → ℝ), Function.Bijective t → ¬∃ κ t', Pace.Fits (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t') ∨
      ∀ k, Dense {c : Fin (k + 2) → D | Tells V ι ψ c} := by
  by_cases h : ∃ (m : ℕ) (c : Fin m → D), Far V ι c
  · obtain ⟨m, f, far⟩ := h
    refine Or.inr fun k => ?_
    obtain ⟨a, ha⟩ := Levels.found w inf k
    obtain ⟨b, hb⟩ := (endless dense long (Levels.not_number inf) k).1.nonempty
    exact one_each w far ha hb
  · push_neg at h
    exact Or.inl fun m c R t bij q => h m c ((Criterion.exactly w c bij).mp q)

#print axioms mix
#print axioms one_each
#print axioms number
#print axioms time
#print axioms all_or_none
end Decided
