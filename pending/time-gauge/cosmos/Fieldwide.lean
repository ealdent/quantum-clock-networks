import Fieldheld
import Fieldflow

/- **The energy of a state from one size of space to the next, for states that are not zero for large fields.**

The setting is that of `Fieldflow`: one common size `a` of space, a field with the values `f x` at `n` places that can act on each other, and a state that solves the usual equation without time with a positive potential (`Tame`, `Solves`). In `Fieldflow` the state had to be exactly zero for large fields at one size `a₀`. Here this is replaced by a weaker condition (`Bounded`).

**What the condition means.** One looks at the state at one size `a₀` only, and only at fields up to `R₁`. The first part says that the state is not mainly at large fields: between `R₀` and `R₁` there can be more of it than below `R₀`, but not more than a fixed number `Θ` of times, and this number must be the same for all `K`. `Θ` can be as large as one likes. The second part says that the momenta of the field are bounded, as in `Fieldflow`. Fields larger than `R₁` do not matter at all, and the sum over all fields does not have to be finite. A state that is zero above `R₀` satisfies the first part with `Θ = 1` (`starts_bounded`). `Anystart` shows that every smooth start of the usual form satisfies it with some `Θ`, for example a bell curve around zero with a fixed width. What is left out is a state that grows with the field like `exp (K c f)`: for such a state `Θ` would have to grow with `K`. This last example is not proved here.

**What is proved.** For all large `K` all of the state with its slopes between the sizes `α` and `β`, for fields up to `r₂`, is at most `L` times the state between `α'` and `β'`, for fields up to `R₀ + (β - α) + 1` (`wide`). `L` and the least `K` do not depend on `K` and not on the state. For this `R₁` has to be at least `√n * (r₂ + 1) + (β - α) + 1`. The condition of `Fieldflow` is a special case (`starts_bounded`, `wide_starts`).

**What this does not show.** That solutions exist is shown in `Fieldexists` and not here. It is not shown that the condition is necessary. The condition at the one size `a₀` stays, and it has to hold with the same `P` and `Θ` for all `K` that one wants to compare. Nothing is said about fields larger than `r₂`. There is one size for all places, and the number of places is finite. `L` and the least `K` depend on the number of places, on the radii, on `P` and on `Θ`, and no good values are given. Nothing is shown if the potential is negative or zero somewhere between `α` and `β`. -/
namespace Fieldwide
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Fieldenergy Fieldslopes Fieldbalance Fieldlocal Fieldheld Strongweak Fieldflow

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **What is asked of the state at the one size `a₀`.** Only fields up to `R₁` count, and the two conditions compare them with the fields up to `R₀`. In the larger ball there is at most `Θ` times as much of the state and its slopes as in the smaller one; `Θ` can be any number. And the momenta along the field are bounded: the squares of the slopes of the slopes in the larger ball are at most `P ^ 2` times the state and its slopes in the smaller one. Nothing is asked for fields larger than `R₁`, and nothing at another size. -/
structure Bounded (K a₀ R₀ R₁ P Θ : ℝ) (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) : Prop where
  bulk : ∫ f in disc n R₁, (K⁻¹ ^ 2 * ∑ i, ‖Ψ₁ i (join a₀ f)‖ ^ 2 + ‖Ψ (join a₀ f)‖ ^ 2) ≤ Θ * ∫ f in disc n R₀, (K⁻¹ ^ 2 * ∑ i, ‖Ψ₁ i (join a₀ f)‖ ^ 2 + ‖Ψ (join a₀ f)‖ ^ 2)
  momenta : ∑ x : Fin n, ∫ f in disc n R₁, K⁻¹ ^ 4 * ∑ i, ‖Ψ₂ i x.succ (join a₀ f)‖ ^ 2 ≤ P ^ 2 * ∫ f in disc n R₀, (K⁻¹ ^ 2 * ∑ i, ‖Ψ₁ i (join a₀ f)‖ ^ 2 + ‖Ψ (join a₀ f)‖ ^ 2)

/-- **The condition of `Fieldflow` is a special case, with `Θ = 1`.** A state that is zero for fields larger than `R₀` at the size `a₀` and has bounded momenta there satisfies the new condition for every `R₁ ≥ R₀`. -/
theorem starts_bounded {K a₀ R₀ R₁ P : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}
    (so : Solves univ K (flat n) 0 0 0 0 V E Ψ Ψ₁ Ψ₂) (st : Starts K a₀ R₀ P Ψ Ψ₁ Ψ₂) (R0 : 0 ≤ R₀) (le : R₀ ≤ R₁) : Bounded K a₀ R₀ R₁ P 1 Ψ Ψ₁ Ψ₂ := by
  have near : ∀ f ∉ disc n R₀, ∀ᶠ g in 𝓝 f, g ∉ disc n R₀ := fun f hf => (disc_compact (n := n) R₀).isClosed.isOpen_compl.mem_nhds hf
  have z : ∀ f ∉ disc n R₀, Ψ (join a₀ f) = 0 ∧ Ψ₁ 0 (join a₀ f) = 0 := fun f hf => st.data f (not_le.mp hf)
  have z₁ : ∀ f ∉ disc n R₀, ∀ i, Ψ₁ i (join a₀ f) = 0 := fun f hf i => by
    refine Fin.cases (z f hf).2 (fun x => ?_) i
    have sl : HasDerivAt (fun t : ℝ => Ψ (join a₀ (f + t • along x))) (Ψ₁ x.succ (join a₀ f)) 0 := by simpa only [join_place] using so.slope x.succ (join a₀ f) (mem_univ _)
    exact slope_out (g := fun f => Ψ (join a₀ f)) sl ((near f hf).mono fun g hg => (z g hg).1)
  have z₂ : ∀ f ∉ disc n R₀, ∀ i (x : Fin n), Ψ₂ i x.succ (join a₀ f) = 0 := fun f hf i x => by
    have sl : HasDerivAt (fun t : ℝ => Ψ₁ i (join a₀ (f + t • along x))) (Ψ₂ i x.succ (join a₀ f)) 0 := by simpa only [join_place] using so.slope₁ i x.succ (join a₀ f) (mem_univ _)
    exact slope_out (g := fun f => Ψ₁ i (join a₀ f)) sl ((near f hf).mono fun g hg => z₁ g hg i)
  have out : ∀ f ∉ disc n R₁, f ∉ disc n R₀ := fun f hf h => hf (disc_mono R0 le h)
  have e₀ : ∀ f ∉ disc n R₀, K⁻¹ ^ 2 * ∑ i, ‖Ψ₁ i (join a₀ f)‖ ^ 2 + ‖Ψ (join a₀ f)‖ ^ 2 = 0 := fun f hf => by simp [z f hf, z₁ f hf]
  have e₂ : ∀ x : Fin n, ∀ f ∉ disc n R₀, K⁻¹ ^ 4 * ∑ i, ‖Ψ₂ i x.succ (join a₀ f)‖ ^ 2 = 0 := fun x f hf => by simp [z₂ f hf]
  have whole := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) e₀
  refine ⟨?_, ?_⟩
  · rw [whole, setIntegral_eq_integral_of_forall_compl_eq_zero fun f hf => e₀ f (out f hf), one_mul]
  · rw [whole]
    simp only [fun x => setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) fun f hf => e₂ x f (out f hf)]
    exact st.momenta

omit [InnerProductSpace ℂ W] in
/-- A larger number `Θ` is a weaker condition. -/
theorem Bounded.more {K a₀ R₀ R₁ P Θ Θ' : ℝ} {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W} (h : Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂) (le : Θ ≤ Θ') : Bounded K a₀ R₀ R₁ P Θ' Ψ Ψ₁ Ψ₂ :=
  ⟨h.bulk.trans (mul_le_mul_of_nonneg_right le (integral_nonneg fun f => by positivity)), h.momenta⟩

/-- The solution and the bounds of the potential, in the form of the local estimates. -/
theorem solution_near {α β v C M b R₁ K : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (T : Tame α β v C V E) (C0 : 0 ≤ C) (K1 : 1 ≤ K) (K2 : 4 * C ≤ K) (R10 : 0 ≤ R₁) (b0 : 0 ≤ b)
    {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W} (so : Solves univ K (flat n) 0 0 0 0 V E Ψ Ψ₁ Ψ₂) :
    letI := InnerProductSpace.complexToReal (G := W)
    (∀ κ, 0 < κ → κ ≤ 1 → (∀ x : Fin n, ∀ a ∈ Icc α β, ∀ f ∈ Metric.closedBall (0 : Fin n → ℝ) (R₁ + 1), ∀ h : ℝ, |h| ≤ 1 → ‖both κ V E (join a f + h • along x.succ) - both κ V E (join a f)‖ ≤ M * |h|) ∧
      ∀ a ∈ Icc α β, ∀ f ∈ Metric.closedBall (0 : Fin n → ℝ) (R₁ + 1), ∀ u : W, ⟪u, both κ V E (join a f) u⟫_ℝ ≤ b * ‖u‖ ^ 2) →
    Near α β (v / 2) (2 * C + 1) K⁻¹ M b R₁ (both K⁻¹ V E) (both₁ K⁻¹ V E) Ψ Ψ₁ Ψ₂ := by
  letI := InnerProductSpace.complexToReal (G := W)
  intro bd
  have K0 : 0 < K := by linarith
  have small : 4 * K⁻¹ * C ≤ 1 := by rw [mul_right_comm, ← div_eq_mul_inv, div_le_one K0]; exact K2
  have sub : disc n R₁ ⊆ Metric.closedBall 0 (R₁ + 1) := (disc_sub R10).trans (Metric.closedBall_subset_closedBall (by linarith))
  obtain ⟨lip, top⟩ := bd _ (inv_pos.mpr K0) (inv_le_one_of_one_le₀ K1)
  exact ⟨inv_pos.mpr K0, T.firm C0 (inv_pos.mpr K0) small, state_twice so, fun q _ => state_holds so q, b0, fun x a ha f hf => lip x a ha f (sub hf), fun a ha f hf => top a ha f (sub hf)⟩

/-- A larger set of fields has a larger integral, for a function that is nowhere negative. -/
theorem more_fields {j k : Set (Fin n → ℝ)} (kc : IsCompact k) (sub : j ⊆ k) (a : ℝ) (g : (Fin (n + 1) → ℝ) → ℝ) (cg : Continuous g) (g0 : ∀ q, 0 ≤ g q) : ∫ f in j, g (join a f) ≤ ∫ f in k, g (join a f) :=
  setIntegral_mono_set (f := fun f => g (join a f)) (adds kc a (g := g) cg) (Filter.Eventually.of_forall fun _ => g0 _) sub.eventuallyLE

omit [InnerProductSpace ℂ W] in
/-- The state and its slopes are not negative. -/
theorem full_pos (κ : ℝ) (φ : (Fin (n + 1) → ℝ) → W) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (q : Fin (n + 1) → ℝ) : 0 ≤ full κ φ φ₁ q := by
  unfold full
  positivity

/-- **The state at every size, for a ball of fields,** with the two conditions on the radius apart. -/
theorem slices [CompleteSpace W] {α β α' β' a₀ R₀ r₂ R₁ P Θ v C : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (T : Tame α β v C V E) (h₀ : a₀ ∈ Icc α β) (hα : α ≤ α') (w : α' < β') (hβ : β' ≤ β) (R0 : 0 ≤ R₀) (Θ0 : 0 ≤ Θ) (r0 : 0 ≤ r₂)
    (c₁ : R₀ + 2 * (β - α) + 3 ≤ R₁) (c₂ : √n * r₂ + (β - α) + 1 ≤ R₁) :
    ∃ L K₀ : ℝ, 0 ≤ L ∧ 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W), Solves univ K (flat n) 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ →
      ∀ a ∈ Icc α β, ∫ f in disc n (√n * r₂), full K⁻¹ Ψ Ψ₁ (join a f) ≤ L * ∫ a in α'..β', ∫ f in disc n (R₀ + (β - α) + 1), ‖Ψ (join a f)‖ ^ 2 := by
  letI := InnerProductSpace.complexToReal (G := W)
  have C0 := T.grow h₀
  have d0 : 0 ≤ β - α := sub_nonneg.mpr (h₀.1.trans h₀.2)
  have R10 : 0 ≤ R₁ := by linarith
  have m0 := half_pos T.low
  obtain ⟨M, b, b0, bd⟩ := T.bounds R10
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp ((2 * C + 1 + 1) * (β - α)) := ⟨_, rfl⟩
  have X0 : 0 < X := hX ▸ Real.exp_pos _
  obtain ⟨G, hG⟩ : ∃ G, G = (1 + b) * Θ := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨U, hU⟩ : ∃ U, U = X * (R₁ ^ 4 * G) := ⟨_, rfl⟩
  have U0 : 0 ≤ U := by rw [hU]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = R₀ + (β - α) + 1 / 2 := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have e : ρ + 1 / 2 = R₀ + (β - α) + 1 := by rw [hρ]; ring
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 + (v / 2)⁻¹) * (256 * (X * ρ ^ 4)) := ⟨_, rfl⟩
  have Y0 : 0 < Y := by rw [hY]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = X * ((R₁ ^ 4 * (P ^ 2 * (1 + (v / 2)⁻¹) + b) + n * (R₁ ^ 4 * (M ^ 2 * ((v / 2)⁻¹ * (16 * (X * R₁ ^ 4)))))) * G) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨L, κ₁, L0, κ₁0, main⟩ := closing (n := n) (W := W) (C := 2 * C + 1) (r := ρ + 1 / 2) (b := b) hα w hβ m0 (by positivity) b0 U0 Y0 A0
  refine ⟨(1 + (v / 2)⁻¹) * (U * L), max 1 (max (4 * C) κ₁⁻¹), by positivity, le_max_left _ _, fun K hK Ψ Ψ₁ Ψ₂ so st a ha => ?_⟩
  have K1 : 1 ≤ K := (le_max_left _ _).trans hK
  have K2 : 4 * C ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have K3 : κ₁⁻¹ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have g := solution_near T C0 K1 K2 R10 b0 so bd
  obtain ⟨e₀, he⟩ : ∃ e₀, e₀ = ∫ f in disc n R₀, full K⁻¹ Ψ Ψ₁ (join a₀ f) := ⟨_, rfl⟩
  have e0 : 0 ≤ e₀ := by rw [he]; exact integral_nonneg fun f => by unfold full; positivity
  have s1 : ∫ f in disc n R₁, dens K⁻¹ (both K⁻¹ V E) Ψ Ψ₁ (join a₀ f) ≤ G * e₀ := by
    have := (g.start h₀).trans (mul_le_mul_of_nonneg_left (show ∫ f in disc n R₁, full K⁻¹ Ψ Ψ₁ (join a₀ f) ≤ Θ * e₀ by rw [he]; exact st.bulk) (by positivity))
    rwa [← mul_assoc, ← hG] at this
  have up : ∀ s, 0 ≤ s → s + (β - α) + 1 ≤ R₁ → ∀ a ∈ Icc α β, ∫ f in disc n s, dens K⁻¹ (both K⁻¹ V E) Ψ Ψ₁ (join a f) ≤ U * e₀ := fun s s0 le a ha => by
    have := (g.up h₀ ha s0 le).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s1 (by positivity)) (Real.exp_pos _).le)
    rw [← hX] at this
    rw [hU]
    linarith
  have low : ∀ a ∈ Icc α β, e₀ ≤ Y * ∫ f in disc n (ρ + 1 / 2), bump (ρ + 1 / 2) f * dens K⁻¹ (both K⁻¹ V E) Ψ Ψ₁ (join a f) := fun a ha => by
    have := g.keeps h₀ ha R0 hρ.ge
    rwa [← he, ← hX, ← hY] at this
  have mom : ∑ x : Fin n, ∫ f in disc n R₁, K⁻¹ ^ 4 * ∑ i, ‖Ψ₂ i x.succ (join a₀ f)‖ ^ 2 ≤ P ^ 2 * ∫ f in disc n R₁, full K⁻¹ Ψ Ψ₁ (join a₀ f) := by
    refine st.momenta.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg P))
    exact more_fields (disc_compact R₁) (disc_mono R0 (by linarith)) a₀ (full K⁻¹ Ψ Ψ₁) (full_cont g.twice.cont g.twice.cont₁) (full_pos _ _ _)
  have sec : ∀ a ∈ Icc α β, ∑ x : Fin n, ∫ f in disc n (ρ + 1 / 2), second K⁻¹ (both K⁻¹ V E) Ψ₁ Ψ₂ x (join a f) ≤ A * e₀ := fun a ha => by
    have := (g.seconds h₀ ha (r := ρ + 1 / 2) (by positivity) (by rw [e]; linarith) mom).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s1 (by positivity)) (Real.exp_pos _).le)
    rw [← hX] at this
    rw [hA]
    linarith
  have sub : disc n (ρ + 1 / 2) ⊆ disc n R₁ := disc_mono (by positivity) (by rw [e]; linarith)
  have last := main K⁻¹ _ _ Ψ Ψ₁ Ψ₂ g.pos (inv_le_of_inv_le₀ κ₁0 K3) g.firm g.twice g.holds (fun a ha f hf => g.top a ha f (sub hf)) e₀ e0 (up _ (by positivity) (by rw [e]; linarith)) low sec
  rw [e] at last
  have f1 := full_le (κ := K⁻¹) g.firm g.twice (disc_compact (n := n) (√n * r₂)) ha
  refine (f1.trans (mul_le_mul_of_nonneg_left ((up _ (by positivity) c₂ a ha).trans (mul_le_mul_of_nonneg_left last U0)) (by positivity))).trans_eq ?_
  ring

/-- With no place at all every ball is everything. -/
theorem disc_none (n0 : n = 0) (ρ : ℝ) : disc n ρ = univ := by
  subst n0
  exact eq_univ_of_forall fun f => by simpa [disc] using sq_nonneg ρ

/-- **The energy of a state from one size of space to the next, for states that are not zero for large fields.** There is one size and there are `n` field values that act on each other in any way, with a positive potential. The only condition on the state is on one size `a₀` and on fields up to `R₁` (`Bounded`). Then for all large `K` all of the state between the sizes `α` and `β` for fields up to `r₂`, with its slopes, is at most `L` times the state between the sizes `α'` and `β'` for fields up to `R₀ + (β - α) + 1`. The numbers `L` and `K₀` do not depend on `K` and not on the state. -/
theorem wide [CompleteSpace W] {α β α' β' a₀ R₀ r₂ R₁ P Θ v C : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (T : Tame α β v C V E) (h₀ : a₀ ∈ Icc α β) (hα : α ≤ α') (w : α' < β') (hβ : β' ≤ β) (R0 : 0 ≤ R₀)
    (hr : R₀ + (β - α) + 1 ≤ r₂) (hR : √n * (r₂ + 1) + (β - α) + 1 ≤ R₁) :
    ∃ L K₀ : ℝ, 0 ≤ L ∧ 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W), Solves univ K (flat n) 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ →
      ∫ q in box n α β r₂, (‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) ≤ L * ∫ q in box n α' β' (R₀ + (β - α) + 1), ‖Ψ q‖ ^ 2 := by
  have d0 : 0 ≤ β - α := sub_nonneg.mpr (h₀.1.trans h₀.2)
  have rr : 0 ≤ R₀ + (β - α) + 1 := by positivity
  have r0 : 0 ≤ r₂ := rr.trans hr
  obtain ⟨R, c₁, c₂, same⟩ : ∃ R, R₀ + 2 * (β - α) + 3 ≤ R ∧ √n * r₂ + (β - α) + 1 ≤ R ∧ disc n R = disc n R₁ := by
    rcases Nat.eq_zero_or_pos n with n0 | n0
    · exact ⟨max (R₀ + 2 * (β - α) + 3) (√n * r₂ + (β - α) + 1), le_max_left _ _, le_max_right _ _, by rw [disc_none n0, disc_none n0]⟩
    · have n1 : 1 ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast n0)
      have := mul_le_mul_of_nonneg_right n1 (by positivity : 0 ≤ r₂ + 1)
      exact ⟨R₁, by linarith, by linarith [Real.sqrt_nonneg n], rfl⟩
  obtain ⟨L, K₀, L0, K01, main⟩ := slices (P := P) T h₀ hα w hβ R0 (abs_nonneg Θ) r0 c₁ c₂
  refine ⟨(β - α) * L, K₀, by positivity, K01, fun K hK Ψ Ψ₁ Ψ₂ so st => ?_⟩
  have st' : Bounded K a₀ R₀ R P |Θ| Ψ Ψ₁ Ψ₂ := by
    have := st.more (le_abs_self Θ)
    exact ⟨by rw [same]; exact this.bulk, by rw [same]; exact this.momenta⟩
  have each := main K hK Ψ Ψ₁ Ψ₂ so st'
  have cΨ : Continuous Ψ := continuousOn_univ.mp so.cont
  have cΨ₁ : ∀ i, Continuous (Ψ₁ i) := fun i => continuousOn_univ.mp (so.cont₁ i)
  have cf : Continuous (full K⁻¹ Ψ Ψ₁) := full_cont cΨ cΨ₁
  have cn : Continuous fun q => ‖Ψ q‖ ^ 2 := cΨ.norm.pow 2
  have sh : ∀ q, ‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 = full K⁻¹ Ψ Ψ₁ q := fun q => by
    simp only [full, norm_smul, mul_pow, ← Finset.mul_sum, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
    ring
  simp only [sh]
  rw [box_sum r0 cf, box_sum rr cn]
  have right : ∫ a in α'..β', ∫ f in disc n (R₀ + (β - α) + 1), ‖Ψ (join a f)‖ ^ 2 ≤ ∫ a in Icc α' β', ∫ f in Metric.closedBall 0 (R₀ + (β - α) + 1), ‖Ψ (join a f)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le w.le, ← integral_Icc_eq_integral_Ioc]
    have i₁ : IntegrableOn (fun a => ∫ f in disc n (R₀ + (β - α) + 1), ‖Ψ (join a f)‖ ^ 2) (Icc α' β') := (slice_cont (disc_compact _) cn).continuousOn.integrableOn_compact isCompact_Icc
    have i₂ : IntegrableOn (fun a => ∫ f in Metric.closedBall 0 (R₀ + (β - α) + 1), ‖Ψ (join a f)‖ ^ 2) (Icc α' β') := (slice_cont (isCompact_closedBall 0 _) cn).continuousOn.integrableOn_compact isCompact_Icc
    exact integral_mono i₁ i₂ fun a => more_fields (isCompact_closedBall 0 _) (disc_sub rr) a (fun q => ‖Ψ q‖ ^ 2) cn fun q => sq_nonneg _
  have left : ∀ a ∈ Icc α β, ∫ f in Metric.closedBall 0 r₂, full K⁻¹ Ψ Ψ₁ (join a f) ≤ L * ∫ a in α'..β', ∫ f in disc n (R₀ + (β - α) + 1), ‖Ψ (join a f)‖ ^ 2 := fun a ha =>
    (more_fields (disc_compact _) (box_disc r0) a (full K⁻¹ Ψ Ψ₁) cf (full_pos _ _ _)).trans (each a ha)
  have i₁ : IntegrableOn (fun a => ∫ f in Metric.closedBall 0 r₂, full K⁻¹ Ψ Ψ₁ (join a f)) (Icc α β) := (slice_cont (isCompact_closedBall 0 r₂) cf).continuousOn.integrableOn_compact isCompact_Icc
  have i₂ : IntegrableOn (fun _ : ℝ => L * ∫ a in α'..β', ∫ f in disc n (R₀ + (β - α) + 1), ‖Ψ (join a f)‖ ^ 2) (Icc α β) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have le := setIntegral_mono_on i₁ i₂ measurableSet_Icc left
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal d0, ← mul_assoc] at le
  exact le.trans (mul_le_mul_of_nonneg_left right (by positivity))

/-- **The same for the condition of `Fieldflow`.** If the state is zero for fields larger than `R₀` at the size `a₀` and its momenta are bounded there, the conclusion of `wide` holds for every `r₂`. -/
theorem wide_starts [CompleteSpace W] {α β α' β' a₀ R₀ r₂ P v C : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (T : Tame α β v C V E) (h₀ : a₀ ∈ Icc α β) (hα : α ≤ α') (w : α' < β') (hβ : β' ≤ β) (R0 : 0 ≤ R₀) (hr : R₀ + (β - α) + 1 ≤ r₂) :
    ∃ L K₀ : ℝ, 0 ≤ L ∧ 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W), Solves univ K (flat n) 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → Starts K a₀ R₀ P Ψ Ψ₁ Ψ₂ →
      ∫ q in box n α β r₂, (‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) ≤ L * ∫ q in box n α' β' (R₀ + (β - α) + 1), ‖Ψ q‖ ^ 2 := by
  obtain ⟨L, K₀, L0, K01, main⟩ := wide (P := P) (Θ := 1) T h₀ hα w hβ R0 hr (le_max_right R₀ _)
  exact ⟨L, K₀, L0, K01, fun K hK Ψ Ψ₁ Ψ₂ so st => main K hK Ψ Ψ₁ Ψ₂ so (starts_bounded so st R0 (le_max_left _ _))⟩

#print axioms starts_bounded
#print axioms Bounded.more
#print axioms solution_near
#print axioms more_fields
#print axioms full_pos
#print axioms slices
#print axioms disc_none
#print axioms wide
#print axioms wide_starts

end Fieldwide
