import Enoughstates
import Inquanta

/- **Near every energy there is a state that never changes.** `Enoughstates` says that there are states of matter and light that never change, and that they span everything. It does not say what energies they have. Without the interaction the energies are known. With an interaction of a bounded strength there is a state that never changes near each of them (`near_energy`). So for an atom and one wave there are such states with about as many quanta as one likes (`atom_near`). -/
namespace Anyenergy
open scoped InnerProductSpace ComplexConjugate
open OneTime Inlight ContinuousLinearMap Stored Waveclocks Truelight Raisedlaw
open Lawstands (Two level beats)
open Inquanta (flip)

section general
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {U₀ U : ℝ → V ≃ₗᵢ[ℂ] V} {H : V →L[ℂ] V}

omit [CompleteSpace V] in
/-- The states with the energy `E`. -/
def at_energy (U : ℝ → V ≃ₗᵢ[ℂ] V) (E : ℝ) : Submodule ℂ V where
  carrier := {v | Sharp U E v}
  add_mem' := fun {a b} ha hb t => by rw [map_add, ha t, hb t, smul_add]
  zero_mem' := fun t => by rw [map_zero, smul_zero]
  smul_mem' := fun c v hv t => by rw [map_smul, hv t, smul_comm]

omit [CompleteSpace V] in
/-- States with different energies are perpendicular. -/
theorem apart {E E' : ℝ} (ne : E ≠ E') {a b : V} (ha : Sharp U E a) (hb : Sharp U E' b) : ⟪a, b⟫_ℂ = 0 := by
  have d : E - E' ≠ 0 := sub_ne_zero.mpr ne
  have h : turn ((E - E') * (Real.pi / (E - E'))) * ⟪a, b⟫_ℂ = ⟪a, b⟫_ℂ := by
    conv_rhs => rw [← (U (Real.pi / (E - E'))).inner_map_map, ha, hb, inner_smul_left, inner_smul_right, ← mul_assoc]
    congr 1
    rw [show conj (turn (-E * (Real.pi / (E - E')))) = turn (E * (Real.pi / (E - E'))) by simp only [turn, ← Complex.exp_conj]; congr 1; simp, ← turn_add]
    congr 1
    ring
  rw [mul_div_cancel₀ _ d, show turn Real.pi = -1 by simp [turn, Complex.exp_pi_mul_I]] at h
  have h' : (2 : ℂ) * ⟪a, b⟫_ℂ = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h').resolve_left two_ne_zero

omit [CompleteSpace V] in
theorem family (U : ℝ → V ≃ₗᵢ[ℂ] V) : OrthogonalFamily ℂ (fun E => at_energy U E) fun E => (at_energy U E).subtypeₗᵢ :=
  fun _ _ ne a b => apart ne a.2 b.2

/-- What a state without the interaction shares with the states that never change, if none of them has an energy near its own. -/
theorem little (hU : Evolves U₀ U fun _ => H) {x : V} {e r : ℝ} (free : ∀ t, U₀ t x = turn (-e * t) • x) (r0 : 0 < r) (far : ∀ E v, Sharp U E v → v ≠ 0 → r ≤ |E - e|) {v : V} (hv : v ∈ ⨆ E, at_energy U E) : r * ‖⟪x, v⟫_ℂ‖ ≤ ‖H x‖ * ‖v‖ := by
  classical
  obtain ⟨p, hp, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hv
  set q : ℝ → V := fun E => ((r / (E - e) : ℝ) : ℂ) • p E with hq
  have each : ∀ E, (r : ℂ) * ⟪x, p E⟫_ℂ = ⟪H x, q E⟫_ℂ := fun E => by
    by_cases z : p E = 0
    · rw [hq]; simp [z]
    · have d : E - e ≠ 0 := fun h => by have := far E _ (hp E) z; rw [h, abs_zero] at this; linarith
      have w := Inquanta.weighs hU free (hp E)
      have s : ⟪x, H (p E)⟫_ℂ = ⟪H x, p E⟫_ℂ := by rw [← adjoint_inner_left, hU.sym 0]
      rw [hq]
      simp only []
      rw [inner_smul_right, ← s, ← w, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ d]
  have total : (r : ℂ) * ⟪x, ∑ E ∈ p.support, p E⟫_ℂ = ⟪H x, ∑ E ∈ p.support, q E⟫_ℂ := by
    rw [inner_sum, inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun E _ => each E
  have len : ‖∑ E ∈ p.support, q E‖ ≤ ‖∑ E ∈ p.support, p E‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    have a1 := (family U).norm_sum (fun E => ⟨q E, (at_energy U E).smul_mem _ (hp E)⟩) p.support
    have a2 := (family U).norm_sum (fun E => ⟨p E, hp E⟩) p.support
    simp only [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, Submodule.coe_norm] at a1 a2
    rw [a1, a2]
    refine Finset.sum_le_sum fun E _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    by_cases z : p E = 0
    · rw [hq]; simp [z]
    · rw [hq]
      simp only []
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos r0]
      have f := far E _ (hp E) z
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (r0.trans_le f)).mpr f)
  have n := congrArg norm total
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le] at n
  rw [Finsupp.sum, n]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left len (norm_nonneg _))

/-- **Near every energy there is a state that never changes.** Without the interaction the state `x` has the energy `e`. The interaction `H` makes a state of the length `‖H x‖` out of it. The states that never change span everything. Then one of them has an energy that differs from `e` by less than any `r` above `‖H x‖`. -/
theorem near_energy (hU : Evolves U₀ U fun _ => H) (dense : (Submodule.span ℂ {v | ∃ E : ℝ, Sharp U E v}).topologicalClosure = ⊤) {x : V} {e r : ℝ} (free : ∀ t, U₀ t x = turn (-e * t) • x) (one : ‖x‖ = 1) (hr : ‖H x‖ < r) : ∃ E : ℝ, |E - e| < r ∧ ∃ v : V, ‖v‖ = 1 ∧ Sharp U E v := by
  by_contra no
  push_neg at no
  have r0 : 0 < r := (norm_nonneg _).trans_lt hr
  have far : ∀ E v, Sharp U E v → v ≠ 0 → r ≤ |E - e| := fun E v hv v0 => by
    by_contra lt
    refine no E (not_le.mp lt) (((‖v‖⁻¹ : ℝ) : ℂ) • v) ?_ ((at_energy U E).smul_mem _ hv)
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr v0)]
  have le : Submodule.span ℂ {v | ∃ E : ℝ, Sharp U E v} ≤ ⨆ E, at_energy U E := Submodule.span_le.mpr fun v ⟨E, h⟩ => Submodule.mem_iSup_of_mem E h
  have closed : IsClosed {v : V | r * ‖⟪x, v⟫_ℂ‖ ≤ ‖H x‖ * ‖v‖} := isClosed_le (by fun_prop) (by fun_prop)
  have all : x ∈ {v : V | r * ‖⟪x, v⟫_ℂ‖ ≤ ‖H x‖ * ‖v‖} := by
    have m : x ∈ (Submodule.span ℂ {v | ∃ E : ℝ, Sharp U E v}).topologicalClosure := by rw [dense]; trivial
    exact closure_minimal (fun v hv => little hU free r0 far (le hv)) closed m
  have h : r * ‖⟪x, x⟫_ℂ‖ ≤ ‖H x‖ * ‖x‖ := all
  rw [inner_self_eq_norm_sq_to_K, one] at h
  simp at h
  linarith
end general

/-- **An atom and one wave with about as many quanta as one likes, in a state that never changes.** The atom acts on the wave with the full interaction, of the strength `a`. For every number `n` of quanta there is a state that never changes, whose energy differs from the energy of `n` quanta by less than `2 |a| + 1`. -/
theorem atom_near {f₀ : ℝ} (f0 : 0 < f₀) (ω a : ℝ) (N n : ℕ) :
    ∃ U : ℝ → Field Unit Two ≃ₗᵢ[ℂ] Field Unit Two, (Evolves (law (fun _ => f₀) (beats ω)) U fun _ => glow (fun _ => flip a) (fun _ => N) {()}) ∧
      ∃ E : ℝ, |E - n * f₀| < 2 * |a| + 1 ∧ ∃ Φ : Field Unit Two, ‖Φ‖ = 1 ∧ ∀ t, U t Φ = turn (-E * t) • Φ := by
  obtain ⟨U, hU, -, dense, -⟩ := Enoughstates.atom_states (f := fun _ => f₀) f0 ω a N
  refine ⟨U, hU, near_energy (V := Field Unit Two) hU dense (x := only (Finsupp.single () n) (level false)) (fun t => ?_) (by rw [Uneventful.only_norm, Lawstands.level_one]) ?_⟩
  · rw [Inquanta.free_turns, energy_one]
    simp
  · refine ((Inquanta.glow_small (flip a) (fun _ => N) () _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Inquanta.flip_small a) zero_le_two) (norm_nonneg _))).trans_lt ?_
    rw [Uneventful.only_norm, Lawstands.level_one]
    linarith

#print axioms apart
#print axioms family
#print axioms little
#print axioms near_energy
#print axioms atom_near
end Anyenergy
