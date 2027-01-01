import Twolists
import Anyenergy

/- **Complete lists of states with sharp energies, for matter and light.** There are three lists. Matter with finitely many levels has a list of its own (`levels`). Without the interaction, matter and light have the list of all patterns of quanta, each with one level of the matter (`free_full`). With any bounded interaction in a box there is a complete list of states that never change (`exact`). This is `Enoughstates.enough` in the form that `Twolists` needs. -/
namespace Fulllists
open scoped InnerProductSpace ComplexConjugate
open OneTime Inlight Stored Waveclocks Raisedlaw Anyenergy Twolists

section matter
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W] {R : ℝ → W ≃ₗᵢ[ℂ] W}

omit [CompleteSpace W] in
/-- **The levels of the matter.** The matter has finitely many independent states, and its law is continuous and does the same at every time. Then there is a complete list of finitely many states `w i` that the law only turns, each with its energy `c i`. -/
theorem levels (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) : ∃ (w : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W) (c : Fin (Module.finrank ℂ W) → ℝ), ∀ i t, R t (w i) = turn (-c i * t) • w i := by
  obtain ⟨h, sym, moves⟩ := Boxlaw.matter cont group
  have s : (h : W →ₗ[ℂ] W).IsSymmetric := sym
  refine ⟨s.eigenvectorBasis rfl, s.eigenvalues rfl, fun i t => ?_⟩
  set q := s.eigenvectorBasis rfl i with hq
  set c := s.eigenvalues rfl i with hc
  have e : h q = (c : ℂ) • q := s.apply_eigenvectorBasis rfl i
  have d : ∀ t, HasDerivAt (fun t => turn (-c * t) • (R t).symm q) 0 t := fun t => by
    refine ((Anyroom.turn_moves (-c) t).smul (moves q t)).congr_deriv ?_
    rw [e, map_smul, smul_smul, smul_smul, ← add_smul]
    convert zero_smul ℂ _
    push_cast
    ring
  have k : turn (-c * t) • (R t).symm q = turn (-c * 0) • (R 0).symm q := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  have zero : (R 0).symm q = q := by
    have z : R 0 q = q := (R 0).injective (by rw [← group, add_zero])
    conv_lhs => rw [← z, LinearIsometryEquiv.symm_apply_apply]
  rw [zero, mul_zero, show turn 0 = 1 by simp [turn], one_smul] at k
  have := congrArg (R t) k
  rw [map_smul, LinearIsometryEquiv.apply_symm_apply] at this
  exact this.symm
end matter

section free
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {ι : Type*} [Fintype ι]

/-- Without the interaction: the pattern `x.1` of quanta, and the matter in the level `x.2`. -/
noncomputable def bare (w : ι → W) (x : (κ →₀ ℕ) × ι) : Field κ W := only x.1 (w x.2)

omit [Countable κ] [Fintype ι] in
theorem bare_inner (w : ι → W) (x : (κ →₀ ℕ) × ι) (v : Field κ W) : ⟪bare w x, v⟫_ℂ = ⟪w x.2, v x.1⟫_ℂ := only_inner _ _ _

omit [Countable κ] in
/-- These states are a complete list. -/
theorem free_full (w : OrthonormalBasis ι ℂ W) : Full (bare (κ := κ) w) where
  ortho := by
    classical
    rw [orthonormal_iff_ite]
    rintro ⟨n, i⟩ ⟨m, j⟩
    rw [bare_inner, bare, only_at]
    have o := orthonormal_iff_ite.mp w.orthonormal i j
    by_cases h : n = m
    · subst h
      rw [if_pos rfl, o]
      simp
    · rw [if_neg h, inner_zero_right, if_neg fun e => h (congrArg Prod.fst e)]
  dense := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    refine same fun n => ?_
    rw [Truecounts.at_zero]
    have z : ∀ i, ⟪w i, v n⟫_ℂ = 0 := fun i => by
      have := (Submodule.mem_orthogonal _ _).mp hv (bare (κ := κ) w (n, i)) (Submodule.subset_span ⟨(n, i), rfl⟩)
      rwa [bare_inner] at this
    have k := w.sum_sq_norm_inner_right (v n)
    simp only [z, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at k
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp k.symm)

omit [CompleteSpace W] [Fintype ι] in
/-- The law without the interaction only turns them. -/
theorem bare_turns {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {w : ι → W} {c : ι → ℝ} (h : ∀ i t, R t (w i) = turn (-c i * t) • w i) (x : (κ →₀ ℕ) × ι) (t : ℝ) : law f R t (bare w x) = turn (-(energy f x.1 + c x.2) * t) • bare w x := by
  rw [bare, Atomlight.law_only, h, Atomlight.only_smul, smul_smul, ← turn_add]
  congr 2
  ring
end free

section exact_
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {U : ℝ → V ≃ₗᵢ[ℂ] V}

/-- If the states with sharp energies span everything, and there are only finitely many independent ones for each energy, then there is a complete list of them. -/
theorem listed (dense : (Submodule.span ℂ {v | ∃ E : ℝ, Sharp U E v}).topologicalClosure = ⊤) (few : ∀ E, FiniteDimensional ℂ (at_energy U E)) : ∃ (J : Type) (e : J → V) (L : J → ℝ), Full e ∧ ∀ j, Sharp U (L j) (e j) := by
  let b := fun E => stdOrthonormalBasis ℂ (at_energy U E)
  refine ⟨Σ E : ℝ, Fin (Module.finrank ℂ (at_energy U E)), fun j => (b j.1 j.2 : V), fun j => j.1, ⟨(family U).orthonormal_sigma_orthonormal fun E => (b E).orthonormal, ?_⟩, fun j => (b j.1 j.2).2⟩
  rw [eq_top_iff, ← dense]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro v ⟨E, hv⟩
  have k := (b E).sum_repr ⟨v, hv⟩
  have k' := congrArg (Subtype.val) k
  rw [show v = ((⟨v, hv⟩ : at_energy U E) : V) from rfl, ← k', Submodule.coe_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨E, i⟩, rfl⟩)
end exact_

section box
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {H : Field κ W →L[ℂ] Field κ W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W}

/-- **With the interaction there is a complete list of states that never change**, each with its energy `L j`. The interaction `H` is any bounded one. -/
theorem exact (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (box : ∀ E : ℝ, {n : κ →₀ ℕ | energy f n ≤ E}.Finite) (hU : Evolves (law f R) U fun _ => H) : ∃ (J : Type) (e : J → Field κ W) (L : J → ℝ), Full e ∧ ∀ j t, U t (e j) = turn (-L j * t) • e j :=
  listed (Enoughstates.enough cont group box hU) fun E => by
    have := Enoughstates.finite cont group box hU E
    exact Submodule.finiteDimensional_of_le (fun v hv => Submodule.subset_span ⟨E, le_rfl, hv⟩ : at_energy U E ≤ Submodule.span ℂ {v | ∃ E' : ℝ, E' ≤ E ∧ ∀ t, U t v = turn (-E' * t) • v})
end box

#print axioms levels
#print axioms bare_inner
#print axioms free_full
#print axioms bare_turns
#print axioms listed
#print axioms exact
end Fulllists
