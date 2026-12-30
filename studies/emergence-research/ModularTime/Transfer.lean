import ModularTime.GenericSample

/-! Relations tested on generic finite dates extend to the entire
analytic curve, including when its coordinates are dependent. -/
namespace ModularTime.Stability
open Set Module MeasureTheory Filter Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {f : ℝ → E} {n : ℕ}

theorem rows (an : AnalyticOnNhd ℝ f univ)
    (full : ∀ φ : Dual ℂ E, (∀ t, φ (f t) = 0) → ∀ z, φ z = 0)
    (le : finrank ℂ E ≤ n) :
    ∀ᵐ T : Fin n → ℝ, Submodule.span ℂ (range (fun i => f (T i))) = ⊤ := by
  induction n,le using Nat.le_induction with
  | base =>
    filter_upwards [almost_rows an full (le_refl _)] with T p
    exact Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card p).trans (Fintype.card_fin _))
  | succ n _ ih =>
    have e := Measure.quasiMeasurePreserving_snd (μ := volume (α := ℝ)) |>.ae ih
    have v := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ)
      0).quasiMeasurePreserving.ae e
    filter_upwards [v] with T h
    apply top_unique
    conv_lhs => rw [← h]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.succAbove 0 i,rfl⟩

theorem span_curve (an : AnalyticOnNhd ℝ f univ) (le : finrank ℂ E ≤ n) :
    ∀ᵐ T : Fin n → ℝ, ∀ φ : Dual ℂ E, (∀ i, φ (f (T i)) = 0) → ∀ t, φ (f t) = 0 := by
  let L := Submodule.span ℂ (range f)
  obtain ⟨R,h⟩ := L.subtype.exists_leftInverse_of_injective L.ker_subtype
  let g := fun t => R (f t)
  have p (v : L) : R (v:E) = v := DFunLike.congr_fun h v
  have a (t : ℝ) : (g t:E) = f t :=
    congrArg L.subtype (p ⟨f t,Submodule.subset_span (mem_range_self t)⟩)
  have ag : AnalyticOnNhd ℝ g univ :=
    (R.toContinuousLinearMap.restrictScalars ℝ).analyticOnNhd univ |>.comp an (mapsTo_univ _ _)
  have full (φ : Dual ℂ L) (z : ∀ t, φ (g t) = 0) (v : L) : φ v = 0 := by
    have u : L ≤ LinearMap.ker (φ.comp R) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      exact z t
    have eq : φ (R (v:E)) = 0 := u v.2
    rwa [p] at eq
  filter_upwards [rows ag full ((Submodule.finrank_le L).trans le)] with T b
  intro φ z t
  have u : Submodule.span ℂ (range fun i => g (T i)) ≤ LinearMap.ker (φ.comp L.subtype) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change φ (g (T i):E) = 0
    rw [a,z]
  have e : φ (g t:E) = 0 := u (by rw [b];trivial : g t ∈ _)
  rwa [a] at e

end
end ModularTime.Stability
