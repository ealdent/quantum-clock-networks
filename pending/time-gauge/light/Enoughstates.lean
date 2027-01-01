import Boxlaw

/- **There are enough states that never change.** The other files say: take any state of matter and light that never changes. Here it is shown that such states exist, and that there are enough of them. Matter and light act on each other with any bounded energy `H`. Nothing is left out of the interaction, and no frequencies are tuned. The room is a box: only finitely many patterns of quanta have an energy up to a given bound. The matter has finitely many independent states. Then the states that never change span everything (`enough`). Those with energies up to a given bound span a space of finite dimension (`finite`). There are such states of arbitrarily high energy (`high`). At the end there is an atom with two levels and one wave of true light (`atom_states`). -/
namespace Enoughstates
open scoped InnerProductSpace
open OneTime Inlight ContinuousLinearMap Stored Waveclocks Truelight Lawstands Raisedlaw Boxlaw

section main
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {H : Field κ W →L[ℂ] Field κ W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W}

/-- **The states that never change span everything.** The matter `W` has finitely many independent states, and any law `R` of its own that is continuous in time and does the same at every time. The room is a box: only finitely many patterns of quanta have an energy up to a given bound. Light and matter act on each other with any bounded energy `H`. The law of the whole is `U`. Then every state of the whole is, up to any error, a sum of finitely many states that `U` only turns, each with its own energy `E`. -/
theorem enough (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (box : ∀ E : ℝ, {n : κ →₀ ℕ | energy f n ≤ E}.Finite) (hU : Evolves (law f R) U fun _ => H) :
    (Submodule.span ℂ {v | ∃ E : ℝ, ∀ t, U t v = turn (-E * t) • v}).topologicalClosure = ⊤ := by
  obtain ⟨A, B, m, h, small⟩ := ready cont group box H
  exact h.dense (V := Field κ W) hU small

/-- **Up to every energy there are only finitely many independent states that never change.** -/
theorem finite (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (box : ∀ E : ℝ, {n : κ →₀ ℕ | energy f n ≤ E}.Finite) (hU : Evolves (law f R) U fun _ => H) (E₀ : ℝ) :
    FiniteDimensional ℂ (Submodule.span ℂ {v | ∃ E : ℝ, E ≤ E₀ ∧ ∀ t, U t v = turn (-E * t) • v}) := by
  obtain ⟨A, B, m, h, small⟩ := ready cont group box H
  exact h.low (V := Field κ W) hU small E₀

/-- **There are states of arbitrarily high energy that never change**, if there is at least one wave and some matter state. -/
theorem high [Nonempty κ] [Nontrivial W] (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (box : ∀ E : ℝ, {n : κ →₀ ℕ | energy f n ≤ E}.Finite) (hU : Evolves (law f R) U fun _ => H) (E₀ : ℝ) :
    ∃ E : ℝ, E₀ ≤ E ∧ ∃ v : Field κ W, ‖v‖ = 1 ∧ ∀ t, U t v = turn (-E * t) • v := by
  obtain ⟨A, B, m, h, small⟩ := ready cont group box H
  exact h.above (V := Field κ W) hU small vast E₀

end main

section atom

/-- The two-level atom has finitely many independent states. -/
theorem two_finite : FiniteDimensional ℂ Two := by
  let F : Two →ₗ[ℂ] Bool → ℂ := { toFun := fun v b => v b, map_add' := fun u v => funext fun b => at_add u v b, map_smul' := fun c v => funext fun b => at_smul c v b }
  exact FiniteDimensional.of_injective F fun u v h => same fun b => congrFun h b

/-- One wave with a positive frequency is a box. -/
theorem one_box {f : Unit → ℝ} (f0 : 0 < f ()) (E : ℝ) : {n : Unit →₀ ℕ | energy f n ≤ E}.Finite := by
  have inj : Function.Injective fun n : Unit →₀ ℕ => n () := fun a b h => Finsupp.ext fun _ => h
  refine Set.Finite.subset ((Set.finite_le_nat ⌊E / f ()⌋₊).preimage inj.injOn) fun n hn => ?_
  have e : n = Finsupp.single () (n ()) := Finsupp.ext fun _ => by rw [Finsupp.single_eq_same]
  have h : energy f n ≤ E := hn
  rw [e, energy_one] at h
  exact Nat.le_floor ((le_div_iff₀ f0).mpr h)

/-- **An atom and one wave of true light, with nothing left out of the interaction.** The atom has two levels at the distance `ω`. The wave has any frequency `f ()` above zero, and it need not fit the atom. The dipole of the atom acts on the wave with the strength `a` times the root of the number of quanta. As everywhere in `Truelight` this root is counted in units of `√N`, and numbers above `N` count as `N`. All four terms are there: the atom can go up or down, and a quantum can be taken or given in both cases. Then there is a law `U` of the whole, and it does the same at every time. The states that never change span everything. Up to every energy there are only finitely many independent ones. And there are such states of length one with arbitrarily high energy. -/
theorem atom_states {f : Unit → ℝ} (f0 : 0 < f ()) (ω a : ℝ) (N : ℕ) :
    ∃ U : ℝ → Field Unit Two ≃ₗᵢ[ℂ] Field Unit Two, (Evolves (law f (beats ω)) U fun _ => glow (fun _ => climb a + adjoint (climb a)) (fun _ => N) {()}) ∧ (∀ s t v, U (s + t) v = U s (U t v)) ∧
      (Submodule.span ℂ {v | ∃ E : ℝ, ∀ t, U t v = turn (-E * t) • v}).topologicalClosure = ⊤ ∧
      (∀ E₀ : ℝ, FiniteDimensional ℂ (Submodule.span ℂ {v | ∃ E : ℝ, E ≤ E₀ ∧ ∀ t, U t v = turn (-E * t) • v})) ∧
      ∀ E₀ : ℝ, ∃ E : ℝ, E₀ ≤ E ∧ ∃ Φ : Field Unit Two, ‖Φ‖ = 1 ∧ ∀ t, U t Φ = turn (-E * t) • Φ := by
  have := two_finite
  have : Nontrivial Two := ⟨level true, 0, norm_ne_zero_iff.mp (by rw [level_one]; exact one_ne_zero)⟩
  obtain ⟨U, hU, -, group⟩ := true_law (f := f) (beats_cont ω) (fun _ => climb a + adjoint (climb a)) (fun _ => N) {()}
  exact ⟨U, hU, group (beats_group ω), enough (beats_cont ω) (beats_group ω) (one_box f0) hU, finite (beats_cont ω) (beats_group ω) (one_box f0) hU, high (beats_cont ω) (beats_group ω) (one_box f0) hU⟩

end atom

#print axioms enough
#print axioms finite
#print axioms high
#print axioms two_finite
#print axioms one_box
#print axioms atom_states
end Enoughstates
