import Beats
import Mathlib.Analysis.Calculus.MeanValue

/- When does some state of the universe never come back? It is enough that one path of states runs away and obeys the law of the universe up to a small total error. Nothing has to be known about the energy operator elsewhere. -/
namespace Escapes
open Typical Bare Beats Filter
open scoped Topology InnerProductSpace

variable {J D : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ}

/-- Moving back what the path has done leaves only the error. -/
theorem undo (w : World V ι U H ψ) {u : ℝ → D} {v : J} {t : ℝ} (d : HasDerivAt (fun t => ι (u t)) v t) (t₀ : ℝ) :
    HasDerivAt (fun t => V (t₀ - t) (ι (u t))) (V (t₀ - t) (v + Complex.I • H (u t))) t := by
  have back : HasDerivAt (fun s => V (t₀ - s) (ι (u t))) (V (t₀ - t) (Complex.I • H (u t))) t := by
    have e : HasDerivAt (fun s => V (t - s) (ι (u t))) (Complex.I • H (u t)) t := by
      have h : HasDerivAt (fun s : ℝ => t - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub t
      have q := (show HasDerivAt (fun s => V s (ι (u t))) (-Complex.I • H (u t)) (t - t) by rw [sub_self]; exact w.energy (u t)).scomp t h
      simpa using q
    have := ((V (t₀ - t)).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t e
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    show V (t₀ - s) (ι (u t)) = V (t₀ - t) (V (t - s) (ι (u t)))
    rw [← w.add]; congr 1; ring_nf
  rw [map_add, hasDerivAt_iff_tendsto_slope] at *
  have c : Tendsto (fun s => V (t₀ - s) v) (𝓝[≠] t) (𝓝 (V (t₀ - t) v)) := (((w.cont v).comp (continuous_const.sub continuous_id)).tendsto t).mono_left nhdsWithin_le_nhds
  have small : Tendsto (fun s => V (t₀ - s) (slope (fun t => ι (u t)) t s - v)) (𝓝[≠] t) (𝓝 0) := by
    refine squeeze_zero_norm (fun s => ((V (t₀ - s)).norm_map _).le) ?_
    exact tendsto_iff_norm_sub_tendsto_zero.mp d
  have := (small.add c).add back
  rw [zero_add] at this
  refine this.congr fun s => ?_
  rw [map_sub, sub_add_cancel, slope_def_module, slope_def_module, slope_def_module, show V (t₀ - s) ((s - t)⁻¹ • (ι (u s) - ι (u t))) = (s - t)⁻¹ • V (t₀ - s) (ι (u s) - ι (u t)) from LinearMap.map_smul_of_tower (V (t₀ - s)).toLinearMap _ _, map_sub, ← smul_add]
  congr 1; abel

/-- **How far the universe is from the path.** `b` adds up the errors of the path. -/
theorem follows (w : World V ι U H ψ) {u : ℝ → D} {v : ℝ → J} {t₀ : ℝ} (d : ∀ t, t₀ ≤ t → HasDerivAt (fun t => ι (u t)) (v t) t) {b b' : ℝ → ℝ} (b0 : 0 ≤ b t₀) (db : ∀ t, t₀ ≤ t → HasDerivAt b (b' t) t)
    (err : ∀ t, t₀ ≤ t → ‖v t + Complex.I • H (u t)‖ ≤ b' t) {t : ℝ} (ht : t₀ ≤ t) : ‖V (t - t₀) (ι (u t₀)) - ι (u t)‖ ≤ b t := by
  have m := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := t₀) (b := t) (f := fun t => V (t₀ - t) (ι (u t)) - ι (u t₀)) (f' := fun t => V (t₀ - t) (v t + Complex.I • H (u t))) (B := b) (B' := b')
    (fun s hs => ((undo w (d s hs.1) t₀).sub_const _).continuousAt.continuousWithinAt) (fun s hs => ((undo w (d s hs.1) t₀).sub_const _).hasDerivWithinAt)
    (by show ‖V (t₀ - t₀) (ι (u t₀)) - ι (u t₀)‖ ≤ b t₀; rw [sub_self, w.none, sub_self, norm_zero]; exact b0) (fun s hs => (db s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (db s hs.1).hasDerivWithinAt) (fun s hs => by rw [LinearIsometry.norm_map]; exact err s hs.1) (Set.right_mem_Icc.mpr ht)
  have e : ‖V (t - t₀) (ι (u t₀)) - ι (u t)‖ = ‖V (t₀ - t) (ι (u t)) - ι (u t₀)‖ := by
    rw [← (V (t₀ - t)).norm_map (V (t - t₀) (ι (u t₀)) - ι (u t)), map_sub, ← w.add, show t₀ - t + (t - t₀) = 0 by ring, w.none, norm_sub_rev]
  rw [e]; exact m

/-- A state comes back in the past if it comes back in the future. -/
theorem mirror (w : World V ι U H ψ) (x : J) (t : ℝ) : ‖V (-t) x - x‖ = ‖V t x - x‖ := by
  rw [← (V t).norm_map (V (-t) x - x), map_sub, ← w.add, add_neg_cancel, w.none, norm_sub_rev]

/-- A state never comes back if at all late times it differs from what it was by a fixed amount. -/
theorem away_of (w : World V ι U H ψ) {x : D} {δ T : ℝ} (δ0 : 0 < δ) (h : ∀ t, T ≤ t → δ ≤ ‖V t (ι x) - ι x‖) : Away V ι x := fun s inf back => by
  have l := tendsto_iff_norm_sub_tendsto_zero.mp (AllOrNone.mem.mp back)
  obtain ⟨n, h₁, h₂⟩ := ((l.eventually_lt_const δ0).and (inf.eventually_ge_atTop T)).exists
  have : ‖V |s n| (ι x) - ι x‖ = ‖V (s n) (ι x) - ι x‖ := by
    rcases abs_cases (s n) with ⟨a, _⟩ | ⟨a, _⟩
    · rw [a]
    · rw [a, mirror w]
  linarith [h _ h₂, this ▸ h₁]

/-- **A path that runs away is enough.** Let a path of states obey the law of the universe up to errors whose sum is at most `r`. If at late times the path is farther than `r` from where it was, its first state never comes back. -/
theorem away (w : World V ι U H ψ) {u : ℝ → D} {v : ℝ → J} {t₀ T r δ : ℝ} (d : ∀ t, t₀ ≤ t → HasDerivAt (fun t => ι (u t)) (v t) t) {b b' : ℝ → ℝ} (b0 : 0 ≤ b t₀) (db : ∀ t, t₀ ≤ t → HasDerivAt b (b' t) t)
    (err : ∀ t, t₀ ≤ t → ‖v t + Complex.I • H (u t)‖ ≤ b' t) (br : ∀ t, t₀ ≤ t → b t ≤ r) (δ0 : 0 < δ) (gone : ∀ t, T ≤ t → r + δ ≤ ‖u t - u t₀‖) : Away V ι (u t₀) := by
  refine away_of w (T := max 0 (T - t₀)) δ0 fun s hs => ?_
  have s0 : t₀ ≤ s + t₀ := by linarith [(le_max_left _ _).trans hs]
  have sT : T ≤ s + t₀ := by linarith [(le_max_right _ _).trans hs]
  have a := (follows w d b0 db err s0).trans (br _ s0)
  have g := gone _ sT
  rw [add_sub_cancel_right] at a
  rw [← ι.norm_map, map_sub] at g
  have := norm_sub_le_norm_sub_add_norm_sub (ι (u (s + t₀))) (V s (ι (u t₀))) (ι (u t₀))
  rw [norm_sub_rev (ι (u (s + t₀))) (V s _)] at this
  linarith

/-- **So time and law come out of almost every question**, in every unchanging state of this universe. -/
theorem time (w : World V ι U H ψ) (dense : DenseRange ι) (state : Decided.State ψ) {u : ℝ → D} {v : ℝ → J} {t₀ T r δ : ℝ} (d : ∀ t, t₀ ≤ t → HasDerivAt (fun t => ι (u t)) (v t) t) {b b' : ℝ → ℝ} (b0 : 0 ≤ b t₀) (db : ∀ t, t₀ ≤ t → HasDerivAt b (b' t) t)
    (err : ∀ t, t₀ ≤ t → ‖v t + Complex.I • H (u t)‖ ≤ b' t) (br : ∀ t, t₀ ≤ t → b t ≤ r) (δ0 : 0 < δ) (gone : ∀ t, T ≤ t → r + δ ≤ ‖u t - u t₀‖) (k : ℕ) : Dense {c : Fin (k + 2) → D | Tells V ι ψ c} :=
  (exactly w dense state).mp ⟨_, away w d b0 db err br δ0 gone⟩ k

#print axioms undo
#print axioms follows
#print axioms away_of
#print axioms away
#print axioms time
end Escapes
