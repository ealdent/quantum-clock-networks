import Typical

/- The case that `typical` leaves open: a universe with infinitely many states, in an unchanging state `Ψ` that has a finite length. Then `Ψ` lies in the domain of the energy operator, and `H Ψ = 0`. -/
namespace Measured
open Boundless Typical Filter
open scoped InnerProductSpace Topology

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J] {ι : D →ₗᵢ[ℂ] J} {H : D →ₗ[ℂ] J} {Ψ : D}

/-- If the energy multiplies each state at right angles to `Ψ` by a number, no question sees change. -/
theorem none (h0 : H Ψ = 0) (one : ∀ z, ⟪Ψ, z⟫_ℂ = 0 → ∃ l : ℂ, H z = l • ι z) {m : Type*} [Fintype m] [DecidableEq m] (c : m → D) : ¬Sees ι H (innerₛₗ ℂ Ψ) c := by
  intro s
  have d := s.1
  refine (means c d).mp s ?_
  by_cases P : Ψ = 0
  · refine ⟨0, fun i => ?_⟩
    have : rest (innerₛₗ ℂ Ψ) c = 0 := by
      have p : part (innerₛₗ ℂ Ψ) c = 0 := funext fun i => by show starRingEnd ℂ ⟪Ψ, c i⟫_ℂ = 0; rw [P, inner_zero_left, map_zero]
      unfold rest state; rw [p, Matrix.mulVec_zero]; simp
    rw [this, map_zero, inner_zero_right, inner_zero_right, mul_zero]
  have N : ⟪Ψ, Ψ⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr P
  set x := rest (innerₛₗ ℂ Ψ) c
  let α := ⟪Ψ, x⟫_ℂ / ⟪Ψ, Ψ⟫_ℂ
  obtain ⟨l, hl⟩ := one (x - α • Ψ) (by rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ N, sub_self])
  rw [map_sub, map_smul, h0, smul_zero, sub_zero] at hl
  refine ⟨l - l * α / (gram c).det, fun i => ?_⟩
  have r : ⟪c i, x⟫_ℂ = (gram c).det * ⟪c i, Ψ⟫_ℂ := by rw [rest_part]; show _ * starRingEnd ℂ ⟪Ψ, c i⟫_ℂ = _; rw [inner_conj_symm]
  rw [hl, inner_smul_right, ι.inner_map_map, inner_sub_right, inner_smul_right, r]
  field_simp

/-- If the energy does anything else, there is a question that sees change, for every number of "yes" states from two on. -/
theorem found (dense : DenseRange ι) (sym : ∀ x y, ⟪ι x, H y⟫_ℂ = ⟪H x, ι y⟫_ℂ) (h0 : H Ψ = 0) (P : Ψ ≠ 0) (big : ¬FiniteDimensional ℂ D) {z : D} (oz : ⟪Ψ, z⟫_ℂ = 0) (two : ∀ l : ℂ, H z ≠ l • ι z) (k : ℕ) :
    ∃ c : Fin (k + 2) → D, Sees ι H (innerₛₗ ℂ Ψ) c := by
  have N : ⟪Ψ, Ψ⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr P
  have z0 : z ≠ 0 := by rintro rfl; exact two 0 (by simp)
  have Z : ⟪z, z⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr z0
  have oz' : ⟪z, Ψ⟫_ℂ = 0 := by rw [← inner_conj_symm, oz, map_zero]
  let μ := ⟪ι z, H z⟫_ℂ / ⟪z, z⟫_ℂ
  -- The energy takes `z` partly to a state at right angles to `z`. There is a state of the domain that sees it.
  obtain ⟨w, hw⟩ : ∃ w, ⟪ι w, H z - μ • ι z⟫_ℂ ≠ 0 := by
    by_contra q
    push_neg at q
    have f : (fun v => ⟪v, H z - μ • ι z⟫_ℂ) = fun _ => 0 := dense.equalizer (by fun_prop) continuous_const (funext q)
    exact two μ (sub_eq_zero.mp (inner_self_eq_zero.mp (congrFun f _)))
  let y := w - (⟪Ψ, w⟫_ℂ / ⟪Ψ, Ψ⟫_ℂ) • Ψ - (⟪z, w⟫_ℂ / ⟪z, z⟫_ℂ) • z
  have Ψy : ⟪Ψ, y⟫_ℂ = 0 := by
    simp only [y, inner_sub_right, inner_smul_right, oz, mul_zero, sub_zero]; rw [div_mul_cancel₀ _ N, sub_self]
  have zy : ⟪z, y⟫_ℂ = 0 := by
    simp only [y, inner_sub_right, inner_smul_right, oz', mul_zero, sub_zero]; rw [div_mul_cancel₀ _ Z, sub_self]
  have Ψz : ⟪ι Ψ, H z⟫_ℂ = 0 := by rw [sym, h0, inner_zero_left]
  have go : ⟪ι y, H z⟫_ℂ ≠ 0 := by
    have : ⟪ι y, H z⟫_ℂ = ⟪ι w, H z - μ • ι z⟫_ℂ := by
      simp only [y, μ, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Ψz, mul_zero, sub_zero, map_div₀, inner_conj_symm, ι.inner_map_map]
      ring
    rwa [this]
  refine Boundless.found (x := Ψ + z) (y := y) ?_ ?_ Ψy ?_ ?_ k
  · show ⟪Ψ, Ψ + z⟫_ℂ ≠ 0
    rwa [inner_add_right, oz, add_zero]
  · rw [inner_add_left, Ψy, zy, add_zero]
  · rwa [map_add, h0, zero_add]
  · -- Two conditions leave infinitely many dimensions.
    intro fin
    let T : D →ₗ[ℂ] ℂ × ℂ := (innerₛₗ ℂ Ψ).prod (innerₛₗ ℂ (Ψ + z))
    have e : LinearMap.ker T = LinearMap.ker (innerₛₗ ℂ Ψ) ⊓ LinearMap.ker (innerₛₗ ℂ (Ψ + z)) := LinearMap.ker_prod _ _
    have : FiniteDimensional ℂ (LinearMap.ker T) := by rw [e]; exact fin
    have : FiniteDimensional ℂ (D ⧸ LinearMap.ker T) := T.quotKerEquivRange.symm.finiteDimensional
    exact big (Module.Finite.of_submodule_quotient (LinearMap.ker T))

variable {V : ℝ → J →ₗᵢ[ℂ] J} {U : ℝ → D → D}

/-- **Time for almost every question, or for none.** Let the unchanging state have a finite length. Either the energy multiplies each state at right angles to it by a number, and then no question sees change. Or near every
    question with finitely many "yes" states, two or more, there is a question that sees time. -/
theorem either (w : World V ι U H (innerₛₗ ℂ Ψ)) (dense : DenseRange ι) (sym : ∀ x y, ⟪ι x, H y⟫_ℂ = ⟪H x, ι y⟫_ℂ) (h0 : H Ψ = 0) (P : Ψ ≠ 0) (big : ¬FiniteDimensional ℂ D) :
    ((∀ z, ⟪Ψ, z⟫_ℂ = 0 → ∃ l : ℂ, H z = l • ι z) ∧ ∀ (k : ℕ) (c : Fin k → D), ¬Sees ι H (innerₛₗ ℂ Ψ) c) ∨
      ∀ k : ℕ, Dense {c : Fin (k + 2) → D | Time V ι (innerₛₗ ℂ Ψ) c} ∧ ∀ c₀ : Fin (k + 2) → D, ∃ c₁ : Fin (k + 2) → D, {s : ℝ | ¬Time V ι (innerₛₗ ℂ Ψ) fun i => c₀ i + (s : ℂ) • (c₁ i - c₀ i)}.Finite := by
  by_cases one : ∀ z, ⟪Ψ, z⟫_ℂ = 0 → ∃ l : ℂ, H z = l • ι z
  · exact Or.inl ⟨one, fun k c => none h0 one c⟩
  · push_neg at one
    obtain ⟨z, oz, two⟩ := one
    refine Or.inr fun k => ?_
    obtain ⟨c₁, h₁⟩ := found dense sym h0 P big oz two k
    have fin : ∀ c₀ : Fin (k + 2) → D, {s : ℝ | ¬Time V ι (innerₛₗ ℂ Ψ) fun i => c₀ i + (s : ℂ) • (c₁ i - c₀ i)}.Finite := fun c₀ => (line h₁ c₀).subset fun s hs q => hs (time w q)
    refine ⟨fun c₀ => ?_, fun c₀ => ⟨c₁, fin c₀⟩⟩
    have t : Tendsto (fun s : ℝ => fun i => c₀ i + (s : ℂ) • (c₁ i - c₀ i)) (𝓝[≠] 0) (𝓝 c₀) := by
      have : Continuous fun s : ℝ => fun i => c₀ i + (s : ℂ) • (c₁ i - c₀ i) := by fun_prop
      have := this.tendsto 0
      simp only [Complex.ofReal_zero, zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto t ?_
    have fin := (fin c₀).subset (Set.diff_subset (t := {0}))
    have : ({s : ℝ | ¬Time V ι (innerₛₗ ℂ Ψ) fun i => c₀ i + (s : ℂ) • (c₁ i - c₀ i)} \ {0})ᶜ ∈ 𝓝 (0 : ℝ) := fin.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with s h₂ h₃
    by_contra q
    exact h₂ ⟨q, h₃⟩

#print axioms none
#print axioms found
#print axioms either
end Measured
