import Lighttime

/- **The size of the universe acts on the matter, and light still shows a time.** In a closed universe the total energy is zero. This is the demand of general relativity if gravity has only the size of space. Here `R₀` is the law of size and matter without any action between them, and `V` is the energy with which the size acts on the matter, for example because the mass of the matter counts more in a large space. Light has no mass, and in the right units its waves do not notice the size. **In every solution with the total energy zero, size and matter together obey Schrödinger's equation, with `V` and with the force of the classical light that is found.** The phases of the light are the time. The bound for the error is the one of `Lighttime.light_time` (`size_and_matter`). So `V` is not put in as a small disturbance. -/
namespace Sizeacts
open MeasureTheory Filter Topology OneTime Portrait Asklight Courses Lightclock Coursetime Lighttime ContinuousLinearMap
open Inlight (Evolves)
open scoped InnerProductSpace ComplexConjugate

section laws
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The product rule for a path of isometries that is only known on each state. -/
theorem product {P : ℝ → V ≃ₗᵢ[ℂ] V} {P' : V → V} {t : ℝ} (hP : ∀ x, HasDerivAt (fun s => P s x) (P' x) t) {y : ℝ → V} {y' : V} (hy : HasDerivAt y y' t) : HasDerivAt (fun s => P s (y s)) (P t y' + P' (y t)) t := by
  rw [hasDerivAt_iff_tendsto_slope] at hy ⊢
  have e : slope (fun s => P s (y s)) t = fun s => P s (slope y t s) + slope (fun s => P s (y t)) t s := funext fun s => by
    simp only [slope_def_module, map_sub, LinearIsometryEquiv.map_smul, ← Complex.coe_smul]
    rw [← smul_add, sub_add_sub_cancel]
  rw [e]
  refine Tendsto.add ?_ (hasDerivAt_iff_tendsto_slope.mp (hP (y t)))
  have c : Tendsto (fun s => P s y') (𝓝[≠] t) (𝓝 (P t y')) := (hP y').continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have d : Tendsto (fun s => P s (slope y t s - y')) (𝓝[≠] t) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [LinearIsometryEquiv.norm_map]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hy
  simpa only [map_sub, sub_add_cancel, zero_add] using d.add c

variable [CompleteSpace V]

/-- **Two energies one after the other are one energy.** `R` is the law `R₀` with the additional energy `K`, and `M` is the law `R` with the additional energy `F`. Then `M` is the law `R₀` with `K + F`. -/
theorem joined {R₀ R M : ℝ → V ≃ₗᵢ[ℂ] V} {K F : ℝ → V →L[ℂ] V} (h : Evolves R₀ R K) (h' : Evolves R M F) : Evolves R₀ M fun t => K t + F t where
  sym t := by rw [map_add, h.sym, h'.sym]
  start x := by rw [h'.start, h.start]
  moves x t := by
    have p := product (P := fun s => (R s).trans (R₀ s).symm) (P' := fun x => -Complex.I • (R₀ t).symm (K t (R t x))) (fun x => h.moves x t) (h'.moves x t)
    have e : (fun s => ((R s).trans (R₀ s).symm) ((R s).symm (M s x))) = fun s => (R₀ s).symm (M s x) := funext fun s => by simp
    simp only [e] at p
    refine p.congr_deriv ?_
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.apply_symm_apply, add_apply, map_add, smul_add]
    exact add_comm _ _

end laws

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **A time for the size and the matter, out of a universe with the total energy zero.** `W` contains the size of the universe and the matter. `R₀` is their law without any action between them, and `B` is the energy with which the size acts on the matter. There is a law `R` of size and matter with this energy. Take any solution `Φ` of the equation without time for size, matter and light together, with the total energy zero. Find the light in the classical light `turned f t z`. Then size and matter are in the state into which Schrödinger's equation, with `B` and with the force of this light, changes the state found at `z` in the time `t`. The mean square of the error is at most `(g t) ^ 2`. -/
theorem size_and_matter {R₀ : ℝ → W ≃ₗᵢ[ℂ] W} (cont : ∀ x, Continuous fun t => R₀ t x) (start : ∀ v, R₀ 0 v = v) {B : W →L[ℂ] W} (sym : adjoint B = B) :
    ∃ R : ℝ → W ≃ₗᵢ[ℂ] W, Evolves R₀ R (fun _ => B) ∧ ∀ (f : κ → ℝ) (A : κ → W →L[ℂ] W) (g : ℝ) (Φ : (κ →₀ ℕ) → W), HasSum (fun n => ‖Φ n‖ ^ 2) 1 → Timeless f R A 0 Φ → ∑ k, ‖A k‖ ^ 2 ≤ g ^ 2 →
      ∃ M : (κ → ℂ) → ℝ → W ≃ₗᵢ[ℂ] W, (∀ z, Evolves R₀ (M z) fun t => B + push A (turned f t z)) ∧ ∀ t, 0 ≤ t → ∃ b : (κ → ℂ) → ℝ, Integrable b (area κ) ∧ (∀ᵐ z ∂(area κ), ‖seen Φ (turned f t z) - M z t (seen Φ z)‖ ^ 2 ≤ b z) ∧ ∫ z, b z ∂(area κ) ≤ (g * t) ^ 2 := by
  obtain ⟨R, hR⟩ := Lawstands.exists_law (K := fun _ => B) cont (fun _ => sym) fun _ => continuous_const
  refine ⟨R, hR, fun f A g Φ one h hg => ?_⟩
  obtain ⟨M, hM, near⟩ := light_time (Lawstands.law_cont cont hR) (fun v => by rw [hR.start, start]) one h hg
  refine ⟨M, fun z => joined hR (hM z), fun t t0 => ?_⟩
  obtain ⟨b, i, le, small⟩ := near t t0
  have e : turn (-0 * t) = 1 := by simp [turn]
  simp only [e, one_smul] at le
  exact ⟨b, i, le, small⟩

#print axioms product
#print axioms joined
#print axioms size_and_matter
end Sizeacts
