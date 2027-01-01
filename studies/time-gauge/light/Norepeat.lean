import Mustturn
import Coursetime
import Lawmoves
import Sharpstates

/- **If the force on the matter changes, its state does not come back.** The matter has finitely many levels and the energy `h`, and a force acts on its quantity `d`. Let no state be left alone both by `h` and by `d`. Suppose that the force after the time `s` is another one than before, and that the state of the matter after the time `s` is the same as before, during a whole interval of time. Then the difference of the forces would not act on the matter. So the matter would stay in the states on which `d` gives one fixed number, and its own energy `h` would keep it there. Then some state would be left alone by both (`no_repeat`). -/
namespace Norepeat
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace
open Standstill (acts)
open Bodycourse Drifting Onedipole
open Inlight (Evolves)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **Schrödinger's equation** of matter with the energy `h`. The force `F` acts on the quantity `d`. -/
def Runs (h d : W →L[ℂ] W) (F : ℝ → ℝ) (ψ : ℝ → W) : Prop := ∀ t, HasDerivAt ψ (-Complex.I • (h (ψ t) + (F t : ℂ) • d (ψ t))) t

theorem Runs.cont {h d : W →L[ℂ] W} {F : ℝ → ℝ} {ψ : ℝ → W} (run : Runs h d F ψ) : Continuous ψ := continuous_iff_continuousAt.mpr fun t => (run t).continuousAt

variable [CompleteSpace W]

theorem total_self {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (x : ℝ) : adjoint (h + (x : ℂ) • d) = h + (x : ℂ) • d := by
  rw [map_add, self, LinearIsometryEquiv.map_smulₛₗ, sym, Complex.conj_ofReal]

theorem own_runs {h d : W →L[ℂ] W} {F : ℝ → ℝ} {ψ : ℝ → W} (self : adjoint h = h) (sym : adjoint d = d) (run : Runs h d F ψ) (t : ℝ) : HasDerivAt (fun t => own (ψ t)) (-Complex.I • acts (h + (F t : ℂ) • d) (own (ψ t))) t := by
  refine (step_moves (run t) (run t)).congr_deriv ?_
  have e : h (ψ t) + (F t : ℂ) • d (ψ t) = (h + (F t : ℂ) • d) (ψ t) := rfl
  rw [e, step_smul_right, step_smul_left, acts_own (total_self self sym _), map_neg, Complex.conj_I, smul_sub, neg_neg, neg_smul, neg_smul]
  abel

/-- The law of the matter in any continuous force. -/
theorem law_there {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) {F : ℝ → ℝ} (cont : Continuous F) : ∃ M : ℝ → W ≃ₗᵢ[ℂ] W, Evolves (fun _ => LinearIsometryEquiv.refl ℂ W) M (fun t => h + (F t : ℂ) • d) ∧ (∀ v, M 0 v = v) ∧ ∀ v, Runs h d F fun t => M t v := by
  obtain ⟨M, hM⟩ := Lawstands.exists_law (U₀ := fun _ => LinearIsometryEquiv.refl ℂ W) (K := fun t => h + (F t : ℂ) • d) (fun _ => continuous_const) (fun t => total_self self sym _) fun x => by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    fun_prop
  exact ⟨M, hM, hM.start, fun v t => hM.moves v t⟩

/-- Nearly the same force and nearly the same start give nearly the same course. -/
theorem courses_near {h d : W →L[ℂ] W} {F F' : ℝ → ℝ} (cF : Continuous F) (cF' : Continuous F') {M : ℝ → W ≃ₗᵢ[ℂ] W} (hM : Evolves (fun _ => LinearIsometryEquiv.refl ℂ W) M fun t => h + (F' t : ℂ) • d) {ψ : ℝ → W} (run : Runs h d F ψ) (len : ∀ t, ‖ψ t‖ = ‖ψ 0‖) {e : ℝ} (near : ∀ t, |F t - F' t| ≤ e) (v : W) {t T : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) : ‖ψ t - M t v‖ ≤ T * (e * (‖d‖ * ‖ψ 0‖)) + ‖ψ 0 - v‖ := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans (near 0)
  have pc := run.cont
  have rc : Continuous fun s => ((F s - F' s : ℝ) : ℂ) • d (ψ s) := by fun_prop
  have k := Coursetime.slip hM (fun _ => rfl) (y := ψ) (ρ := fun s => ((F s - F' s : ℝ) : ℂ) • d (ψ s)) (fun s => by
    refine (run s).congr_deriv ?_
    show _ = -Complex.I • ((h + (F' s : ℂ) • d) (ψ s) + ((F s - F' s : ℝ) : ℂ) • d (ψ s))
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    push_cast
    module) t0 (rc.norm.intervalIntegrable _ _)
  have b := intervalIntegral.integral_mono_on t0 (rc.norm.intervalIntegrable (μ := volume) _ _) (intervalIntegrable_const (c := e * (‖d‖ * ‖ψ 0‖))) fun s _ => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (near s) ?_ (norm_nonneg _) e0
    rw [← len s]
    exact d.le_opNorm _
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at b
  have t1 : t * (e * (‖d‖ * ‖ψ 0‖)) ≤ T * (e * (‖d‖ * ‖ψ 0‖)) := mul_le_mul_of_nonneg_right tT (by positivity)
  have m : ‖M t (ψ 0) - M t v‖ = ‖ψ 0 - v‖ := by rw [← map_sub, LinearIsometryEquiv.norm_map]
  calc ‖ψ t - M t v‖ = ‖(ψ t - M t (ψ 0)) + (M t (ψ 0) - M t v)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (by rw [m]; linarith)

/-- **Nothing comes back.** Let the matter with finitely many levels run in a force `F` that is not the same after the time `s`. Then it cannot be true at all times of an interval that its state after the time `s` is the same as before, if no state is left alone both by `h` and by `d`. -/
theorem no_repeat [FiniteDimensional ℂ W] {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (apart : Apart h d) {F : ℝ → ℝ} {φ : ℝ → W} (run : Runs h d F φ) (len : ∀ t, ‖φ t‖ = ‖φ 0‖) (some : φ 0 ≠ 0) {s a b : ℝ} (ab : a < b) (other : ∀ t ∈ Set.Ioo a b, F (t + s) ≠ F t) (same : ∀ t ∈ Set.Ioo a b, own (φ (t + s)) = own (φ t)) : False := by
  have n0 : ∀ t, ‖φ t‖ ≠ 0 := fun t => by rw [len]; exact norm_ne_zero_iff.mpr some
  have v0 : ∀ t, φ t ≠ 0 := fun t => norm_ne_zero_iff.mp (n0 t)
  have ic : ∀ t, ⟪φ t, φ t⟫_ℂ ≠ 0 := fun t => inner_self_ne_zero.mpr (v0 t)
  -- the quantity `d` does nothing to the state
  have calm : ∀ t ∈ Set.Ioo a b, acts d (own (φ t)) = 0 := fun t ht => by
    have d1 : HasDerivAt (fun t => own (φ (t + s))) (-Complex.I • acts (h + (F (t + s) : ℂ) • d) (own (φ (t + s)))) t := (own_runs self sym run (t + s)).comp_add_const t s
    have d2 := own_runs self sym run t
    have ev : (fun t => own (φ (t + s))) =ᶠ[𝓝 t] fun t => own (φ t) := Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) same
    have e := (d1.congr_of_eventuallyEq ev.symm).unique d2
    rw [same t ht, acts_plus, acts_plus, Mustturn.acts_times, Mustturn.acts_times] at e
    have e' := smul_right_injective (W →L[ℂ] W) (neg_ne_zero.mpr Complex.I_ne_zero) e
    have e2 : ((F (t + s) : ℂ) - F t) • acts d (own (φ t)) = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel e'
    exact (smul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr (by exact_mod_cast other t ht))
  -- so `d` gives back a multiple of it
  set c : ℝ → ℂ := fun t => ⟪d (φ t), φ t⟫_ℂ / ⟪φ 0, φ 0⟫_ℂ with hc
  have sq : ∀ t, ⟪φ t, φ t⟫_ℂ = ⟪φ 0, φ 0⟫_ℂ := fun t => by rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, len]
  have mult : ∀ t ∈ Set.Ioo a b, d (φ t) = c t • φ t := fun t ht => by
    have k := congrArg (fun A : W →L[ℂ] W => A (φ t)) (calm t ht)
    simp only [acts_own sym, ContinuousLinearMap.sub_apply, Friedmann.step_at, ContinuousLinearMap.zero_apply] at k
    rw [sub_eq_zero, sq] at k
    rw [hc]
    simp only
    rw [div_eq_inv_mul, mul_smul, ← k, smul_smul, inv_mul_cancel₀ (ic 0), one_smul]
  -- the multiple does not change
  have symi : ∀ x y, ⟪d x, y⟫_ℂ = ⟪x, d y⟫_ℂ := fun x y => by rw [← adjoint_inner_right, sym]
  have hsym : ∀ x y, ⟪h x, y⟫_ℂ = ⟪x, h y⟫_ℂ := fun x y => by rw [← adjoint_inner_right, self]
  have real : ∀ t, (starRingEnd ℂ) (c t) = c t := fun t => by
    rw [hc]
    simp only
    rw [map_div₀, inner_conj_symm, inner_conj_symm, symi]
  have rate : ∀ t ∈ Set.Ioo a b, HasDerivAt c 0 t := fun t ht => by
    have dd : HasDerivAt (fun t => d (φ t)) (d (-Complex.I • (h (φ t) + (F t : ℂ) • d (φ t)))) t := (d.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (run t)
    have k := (dd.inner ℂ (run t)).div_const ⟪φ 0, φ 0⟫_ℂ
    refine k.congr_deriv ?_
    have m := mult t ht
    have g : ⟪d (φ t), -Complex.I • (h (φ t) + (F t : ℂ) • d (φ t))⟫_ℂ + ⟪d (-Complex.I • (h (φ t) + (F t : ℂ) • d (φ t))), φ t⟫_ℂ = 0 := by
      rw [symi (-Complex.I • _), m]
      simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, real, hsym, map_neg, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [g, zero_div]
  obtain ⟨m, hm⟩ : ∃ m, m ∈ Set.Ioo a b := ⟨(a + b) / 2, by constructor <;> linarith⟩
  have fixed : ∀ t ∈ Set.Ioo a b, c t = c m := fun t ht => by
    have k := (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (fun u hu => (rate u hu).hasDerivWithinAt) (fun u _ => by rw [norm_zero]) hm ht
    rw [zero_mul] at k
    exact sub_eq_zero.mp (norm_le_zero_iff.mp k)
  -- the space of all states that occur
  set U : Submodule ℂ W := Submodule.span ℂ (φ '' Set.Ioo a b) with hU
  have inU : ∀ t ∈ Set.Ioo a b, φ t ∈ U := fun t ht => Submodule.subset_span ⟨t, ht, rfl⟩
  have onU : ∀ u ∈ U, d u = c m • u := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht, rfl⟩ := hx
      rw [mult t ht, fixed t ht]
    | zero => rw [map_zero, smul_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
    | smul z x _ hx => rw [map_smul, hx, smul_comm]
  have keeps : ∀ t ∈ Set.Ioo a b, h (φ t) ∈ U := fun t ht => by
    have dU : -Complex.I • (h (φ t) + (F t : ℂ) • d (φ t)) ∈ U := by
      rw [← Submodule.orthogonal_orthogonal U, Submodule.mem_orthogonal]
      intro y hy
      have k := (hasDerivAt_const t y).inner ℂ (run t)
      have z : (fun t => ⟪y, φ t⟫_ℂ) =ᶠ[𝓝 t] fun _ => 0 := Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun u hu => (Submodule.mem_orthogonal' U y).mp hy _ (inU u hu)
      have e := (k.congr_of_eventuallyEq z.symm).unique (hasDerivAt_const t (0 : ℂ))
      simpa using e
    have e : h (φ t) = Complex.I • (-Complex.I • (h (φ t) + (F t : ℂ) • d (φ t))) - (F t : ℂ) • d (φ t) := by
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, add_sub_cancel_right]
    rw [e, onU _ (inU t ht)]
    exact U.sub_mem (U.smul_mem _ (by rwa [← onU _ (inU t ht)])) (U.smul_mem _ (U.smul_mem _ (inU t ht)))
  have hU' : ∀ u ∈ U, h u ∈ U := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht, rfl⟩ := hx
      exact keeps t ht
    | zero => rw [map_zero]; exact U.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
    | smul z x _ hx => rw [map_smul]; exact U.smul_mem _ hx
  haveI : Nontrivial U := ⟨⟨⟨φ m, inU m hm⟩, 0, fun e => v0 m (congrArg Subtype.val e)⟩⟩
  haveI : ProperSpace U := FiniteDimensional.proper ℂ U
  set g : U →L[ℂ] U := (h ∘L U.subtypeL).codRestrict U fun u => hU' u u.2 with hg
  obtain ⟨μ, u, uz, hu⟩ := Sharpstates.one (G := g) (fun x y => hsym (x : W) (y : W)) fun r => ((isCompact_closedBall (0 : U) r).image g.continuous).totallyBounded
  have hu1 : h (u : W) = μ • (u : W) := congrArg Subtype.val hu
  have u0 : (u : W) ≠ 0 := fun e => uz (Subtype.ext e)
  have un : ‖(u : W)‖ ≠ 0 := norm_ne_zero_iff.mpr u0
  refine apart (((‖(u : W)‖⁻¹ : ℝ) : ℂ) • (u : W)) ?_ ⟨μ, ?_⟩ ⟨c m, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ un]
  · rw [map_smul, hu1, smul_comm]
  · rw [map_smul, onU _ u.2, smul_comm]

#print axioms Runs.cont
#print axioms total_self
#print axioms own_runs
#print axioms law_there
#print axioms courses_near
#print axioms no_repeat
end Norepeat
