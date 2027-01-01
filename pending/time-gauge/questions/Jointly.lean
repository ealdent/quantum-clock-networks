import Suffices
import Common

/- One time for the whole universe. Different questions have different rests and different histories. Do they have one time? -/
namespace Jointly
open Typical Untold Bare Filter
open scoped InnerProductSpace Topology

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ}

/-- Two questions share one time. The readings of both come without numbers. Somebody finds a time `t'` for the readings of the one and a time `s'` for those of the other, which fit the differences between them, and in such a way that the size
    of the product of a reading of the one and a reading of the other depends on the time between them only. Then the two times run at the same rate and in the same direction. -/
def OneTime (V : ℝ → J →ₗᵢ[ℂ] J) (ι : D →ₗᵢ[ℂ] J) {k m : ℕ} (c : Fin k → D) (c' : Fin m → D) : Prop :=
  ∀ (R R' : Type) (t : R → ℝ) (s : R' → ℝ), Function.Bijective t → Function.Bijective s → ∀ (κ κ' : ℝ) (t' : R → ℝ) (s' : R' → ℝ) (g : ℝ → ℝ),
    Pace.Fits (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t' → Pace.Fits (fun a b => ‖asked V ι c' (s a) - asked V ι c' (s b)‖) κ' s' →
      (∀ r r', ‖asked V ι c (t r) ∘L asked V ι c' (s r')‖ = g (t' r - s' r')) → ∃ a a' u : ℝ, u ≠ 0 ∧ (∀ r, t' r = a + u * t r) ∧ ∀ r, s' r = a' + u * s r

variable (w : World V ι U H ψ)
include w

/-- Two questions that are not at right angles share one time. -/
theorem share (l : Leaves V ι) {k m : ℕ} {c : Fin k → D} {c' : Fin m → D} {i : Fin k} {j : Fin m} (h : ⟪c i, c' j⟫_ℂ ≠ 0) : OneTime V ι c c' := by
  intro R R' t s bt bs κ κ' t' s' g ft fs hg
  have c0 : c i ≠ 0 := fun z => h (by rw [z, inner_zero_left])
  have c0' : c' j ≠ 0 := fun z => h (by rw [z, inner_zero_right])
  obtain ⟨r, hr⟩ := bt.2 0
  obtain ⟨r', hr'⟩ := bs.2 0
  refine Common.common w l ⟨i, c0⟩ ⟨j, c0'⟩ bt bs (fun _ => rfl) (fun _ => rfl) ⟨r, r', fun z => h ?_⟩ ft fs hg
  -- Both questions are answered by "yes" in their own states.
  have keep : ∀ {k : ℕ} (c : Fin k → D) (i : Fin k), asked V ι c 0 (ι (c i)) = ι (c i) := fun c i => by
    obtain ⟨n, b, -, pos, fix, -⟩ := parts w c
    by_cases z : c i = 0
    · rw [z, map_zero, map_zero]
    · exact (fix ⟨0, pos ⟨i, z⟩⟩ (c i)).2 (Submodule.subset_span ⟨i, rfl⟩)
  have a := DFunLike.congr_fun z (ι (c' j))
  rw [hr, hr', ContinuousLinearMap.comp_apply, keep, ContinuousLinearMap.zero_apply] at a
  have b := (asks w c).both 0 (ι (c i)) (ι (c' j))
  rw [← asked_apply, ← asked_apply, a, keep, inner_zero_right, ι.inner_map_map] at b
  exact b

/-- **One time.** Let the universe never come back, and take any state of it that never changes. Near any two questions, with `k + 2` and `m + 2` "yes" states, there are two questions that each tell time and law, and that share one time. -/
theorem pairs (dense : DenseRange ι) (l : Leaves V ι) (ne : ψ ≠ 0) (k m : ℕ) :
    Dense {p : (Fin (k + 2) → D) × (Fin (m + 2) → D) | Tells V ι ψ p.1 ∧ Tells V ι ψ p.2 ∧ OneTime V ι p.1 p.2} := by
  obtain ⟨x, x1⟩ : ∃ x : D, ‖x‖ = 1 := by
    obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := by by_contra h; push_neg at h; exact ne (LinearMap.ext h)
    have x0 : x ≠ 0 := fun h => hx (by rw [h, map_zero])
    exact ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, by rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x0)]⟩
  have long := Suffices.unmeasured w l ne
  have both := (Suffices.enough w dense long (x := x) (fun y => l y x) x1 k).prod (Suffices.enough w dense long (x := x) (fun y => l y x) x1 m)
  have op : IsOpen {p : (Fin (k + 2) → D) × (Fin (m + 2) → D) | ⟪p.1 0, p.2 0⟫_ℂ ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  have de : Dense {p : (Fin (k + 2) → D) × (Fin (m + 2) → D) | ⟪p.1 0, p.2 0⟫_ℂ ≠ 0} := fun p => by
    refine mem_closure_iff_nhds.mpr fun O hO => ?_
    -- First make the second question different from zero, then turn the first towards it.
    obtain ⟨A, hA, B, hB, AB⟩ := mem_nhds_prod_iff.mp hO
    obtain ⟨b, hb, b0⟩ := mem_closure_iff_nhds.mp ((Suffices.touch x1 (m + 1)).2 p.2) B hB
    have n : b 0 ≠ 0 := fun z => b0 (by rw [z, inner_zero_left])
    have y1 : ‖((‖b 0‖⁻¹ : ℝ) : ℂ) • b 0‖ = 1 := by rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr n)]
    obtain ⟨a, ha, a0⟩ := mem_closure_iff_nhds.mp ((Suffices.touch y1 (k + 1)).2 p.1) A hA
    refine ⟨(a, b), AB ⟨ha, hb⟩, fun z => a0 ?_⟩
    show ⟪a 0, ((‖b 0‖⁻¹ : ℝ) : ℂ) • b 0⟫_ℂ = 0
    rw [inner_smul_right, show ⟪a 0, b 0⟫_ℂ = 0 from z, mul_zero]
  exact (both.inter_of_isOpen_right de op).mono fun p hp => ⟨hp.1.1, hp.1.2, share w l hp.2⟩

omit w in
theorem number {A : ℝ → ℝ → ℝ} (even : ∀ t s, A t s = A (t - s) 0) {g : ℝ → ℝ} {a a' u u' : ℝ} (n : u ≠ u') (h : ∀ t s, A t s = g (a + u * t - (a' + u' * s))) (x : ℝ) : A x 0 = A 0 0 := by
  -- Both sides are moved along together until the right side has the value it has for `x = 0`.
  have e := h (x + -(u * x) / (u - u')) (-(u * x) / (u - u'))
  rw [even, add_sub_cancel_right] at e
  rw [e, h 0 0]
  congr 1
  have : u - u' ≠ 0 := sub_ne_zero.mpr n
  field_simp
  ring

/-- **When do two questions share one time?** Let both not come back. They share one time if and only if the size of the product of a reading of the one and a reading of the other is not the same for all readings. -/
theorem exactly {k m : ℕ} {c : Fin k → D} {c' : Fin m → D} (f : Far V ι c) (f' : Far V ι c') : OneTime V ι c c' ↔ ∃ x, ‖asked V ι c x ∘L asked V ι c' 0‖ ≠ ‖asked V ι c 0 ∘L asked V ι c' 0‖ := by
  have even := Common.mixed w c c'
  refine ⟨fun o => ?_, fun ⟨x, hx⟩ R R' t s bt bs κ κ' t' s' g ft fs hg => ?_⟩
  · by_contra n
    push_neg at n
    -- If nothing depends on the readings, one of the two times can be turned round.
    obtain ⟨⟨κ, h⟩, -⟩ := untold w f (Function.bijective_id (α := ℝ)) (Q := fun r => asked V ι c r) fun _ => rfl
    obtain ⟨⟨κ', h'⟩, -⟩ := untold w f' (Function.bijective_id (α := ℝ)) (Q := fun r => asked V ι c' r) fun _ => rfl
    obtain ⟨a, a', u, -, e, e'⟩ := o ℝ ℝ id id Function.bijective_id Function.bijective_id κ κ' id (fun r => -id r) (fun _ => ‖asked V ι c 0 ∘L asked V ι c' 0‖) h h'.flip fun r r' => by rw [even, n]
    have h₀ := e 0; have h₁ := e 1; have h₂ := e' 0; have h₃ := e' 1
    simp only [id] at h₀ h₁ h₂ h₃
    linarith
  · obtain ⟨-, un⟩ := untold w f bt (Q := fun r => asked V ι c (t r)) fun _ => rfl
    obtain ⟨-, un'⟩ := untold w f' bs (Q := fun r => asked V ι c' (s r)) fun _ => rfl
    obtain ⟨a, u, u0, e⟩ := un κ t' ft
    obtain ⟨a', u', -, e'⟩ := un' κ' s' fs
    obtain ⟨r, hr⟩ := bt.2.hasRightInverse
    obtain ⟨q, hq⟩ := bs.2.hasRightInverse
    have all : ∀ x y, ‖asked V ι c x ∘L asked V ι c' y‖ = g (a + u * x - (a' + u' * y)) := fun x y => by
      have := hg (r x) (q y)
      rwa [e, e', hr, hq] at this
    by_cases n : u = u'
    · exact ⟨a, a', u, u0, e, by rw [n]; exact e'⟩
    · exact absurd (number (A := fun x y => ‖asked V ι c x ∘L asked V ι c' y‖) even n all x) hx

#print axioms share
#print axioms exactly
#print axioms pairs
end Jointly
