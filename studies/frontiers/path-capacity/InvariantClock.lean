import Frontiers.path_capacity.extensions.RemoteOptimum

/-! If the clock-only POVM must also commute with its Hamiltonian, every conditional state is stationary. A pure fixed orbit can then occupy only one energy. -/
namespace RemoteTime
open PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

variable {C : Clock d} {μ : Measure Interval}
  (R : Joint C J) (D : Reader J)

/-- Only matrix elements within an auxiliary energy eigenspace are used. -/
def invariant : Prop :=
  ∀ s, MeasurableSet s → ∀ a b, R.energy a ≠ R.energy b → D.E s a b = 0

theorem no_coherence (k : invariant R D) (s : Set Interval) (hs : MeasurableSet s) :
    C.quiet (read R.state (D.E s)) := by
  intro i j ne
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro b _
  by_cases e : R.energy b = R.energy a
  · rw [R.steady i j a b (by rw [e];exact fun t => ne (add_right_cancel t)),zero_mul]
  rw [k s hs b a e,mul_zero]

theorem only_one [IsProbabilityMeasure μ] (p : supplies R D μ) (k : invariant R D) :
    ∀ i j, 0 < C.p i → 0 < C.p j → C.energy i = C.energy j := by
  intro i j hi hj
  by_contra h
  have v (s : Set Interval) (hs : MeasurableSet s) : (∫ t in s, C.source.state t i j ∂μ) = 0 := by
    have m := no_coherence R D k s hs i j h
    rw [p s hs] at m
    exact m
  have f : (fun t => C.source.state t i j) =ᵐ[μ] (fun _ => (0:ℂ)) :=
    ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ => (sum_exists μ (C.source.regular.matrix_elem i j)).integrableOn)
      (fun _ _ _ => (integrable_zero _ _ _)) (fun s hs _ => by rw [v s hs,integral_zero])
  obtain ⟨t,ht⟩ := f.exists
  have z (x : ℝ) : wave x ≠ 0 := norm_ne_zero_iff.mp ((wave_norm x).trans_ne one_ne_zero)
  change C.source.state t i j = 0 at ht
  rw [C.cell] at ht
  exact (mul_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hi).ne')
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hj).ne')) (z _)) ht

theorem only_zero [IsProbabilityMeasure μ] (p : supplies R D μ) (k : invariant R D) :
    C.spread = 0 := by
  have e := only_one R D p k
  have m (i) (hi : 0 < C.p i) : C.energy i = C.mean := by
    calc
      _ = ∑ j, C.p j * C.energy i := by rw [← Finset.sum_mul,C.total,one_mul]
      _ = _ := by
        apply sum_congr rfl
        intro j _
        rcases (C.pos j).eq_or_lt with u|u
        · rw [← u,zero_mul,zero_mul]
        rw [e i j hi u]
  have v : C.variance = 0 := by
    apply sum_eq_zero
    intro i _
    rcases (C.pos i).eq_or_lt with u|u
    · rw [← u,zero_mul]
    simp [m i u]
  rw [Clock.spread,v,sqrt_zero]

end
end RemoteTime
