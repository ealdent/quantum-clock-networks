import ModularTime.Windowed

/-! Almost every long enough list of evaluations of a real analytic
curve spans the same finite dimensional space as the entire curve. -/
namespace ModularTime.Stability
open Set Module MeasureTheory Filter Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {f : ℝ → E} {n : ℕ}

theorem discrete_zero {g : ℝ → ℂ} (an : AnalyticOnNhd ℝ g univ) (nz : ∃ x, g x ≠ 0) :
    ∀ᵐ x : ℝ, g x ≠ 0 := by
  rcases an.eqOn_or_eventually_ne_of_preconnected
    (analyticOnNhd_const (v := 0)) isPreconnected_univ with eq|few
  · obtain ⟨x,h⟩ := nz
    exact (h (eq (mem_univ x))).elim
  have m : {x | g x = 0}ᶜ ∈ codiscrete ℝ := few
  have d := (mem_codiscrete'.mp m).2
  rw [compl_compl] at d
  rw [ae_iff]
  simpa using (IsLindelof.of_coe.countable d).measure_zero volume

theorem escape (an : AnalyticOnNhd ℝ f univ)
    (full : ∀ φ : Dual ℂ E, (∀ t, φ (f t) = 0) → ∀ z, φ z = 0)
    (L : Submodule ℂ E) (lt : finrank ℂ L < finrank ℂ E) :
    ∀ᵐ t, f t ∉ L := by
  have ne : L ≠ ⊤ := by
    rintro rfl
    simp at lt
  obtain ⟨v,_,k⟩ := SetLike.exists_of_lt (show L < ⊤ from lt_top_iff_ne_top.mpr ne)
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at k
  push Not at k
  obtain ⟨φ,b,p⟩ := k
  have nz : ∃ t, φ (f t) ≠ 0 := by
    by_contra! w
    exact p (full φ w v)
  have cg : AnalyticOnNhd ℝ (fun t => φ (f t)) univ :=
    ((φ.toContinuousLinearMap.restrictScalars ℝ).analyticOnNhd univ).comp an (mapsTo_univ _ _)
  filter_upwards [discrete_zero cg nz] with t h
  exact fun w => h ((Submodule.mem_dualAnnihilator _).mp b _ w)

theorem almost_rows (an : AnalyticOnNhd ℝ f univ)
    (full : ∀ φ : Dual ℂ E, (∀ t, φ (f t) = 0) → ∀ z, φ z = 0)
    (le : n ≤ finrank ℂ E) :
    ∀ᵐ T : Fin n → ℝ, LinearIndependent ℂ (fun i => f (T i)) := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => linearIndependent_empty_type
  | succ n ih =>
    let insert : ℝ × (Fin n → ℝ) → Fin (n+1) → ℝ := fun y => Fin.cons y.1 y.2
    have ic : Continuous insert := by
      apply continuous_pi
      intro j
      cases j using Fin.cases <;> simp [insert] <;> fun_prop
    let test := fun y => LinearIndependent ℂ (fun i => f (insert y i))
    have meas : MeasurableSet {y | test y} := by
      have fc := an.continuous
      exact (isOpen_setOf_linearIndependent.preimage
        (show Continuous (fun y i => f (insert y i)) by fun_prop)).measurableSet
    have q : ∀ᵐ y : ℝ × (Fin n → ℝ), test y := by
      change ∀ᵐ y ∂(volume.prod volume), test y
      rw [Measure.ae_prod_iff_ae_ae meas,Measure.ae_ae_comm (p := fun x y => test (x,y)) meas]
      filter_upwards [ih (by omega)] with T li
      have l : finrank ℂ (Submodule.span ℂ (range (fun i => f (T i)))) < finrank ℂ E := by
        rw [finrank_span_eq_card li,Fintype.card_fin]
        omega
      filter_upwards [escape an full _ l] with x out
      unfold test
      rw [linearIndependent_fin_succ]
      simpa [Fin.tail,insert] using And.intro li out
    have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ)
      0).quasiMeasurePreserving.ae q
    filter_upwards [h] with T t
    have same : insert ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0) T) = T := by
      exact (Fin.consEquiv (fun _ : Fin (n+1) => ℝ)).apply_symm_apply T
    unfold test at t
    rwa [same] at t

end
end ModularTime.Stability
