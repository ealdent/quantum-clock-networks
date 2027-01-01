import GowdySingularWeak
import Mathlib.Topology.Algebra.Module.WeakDual

/-! # No unitary boundary at zero area in the fixed representation

All physical vectors converge weakly to zero. Every nonzero vector
has constant positive norm, so it has no strong limit, even along an
arbitrary subnet with arbitrary rephasing. The formulas concern
positive areal time tending to zero from above. -/
noncomputable section
namespace ADM.Gowdy.Singular
open Physical Product Filter Set
open Weyl (Time)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 200000

private theorem to_weak_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {ι : Type} {l : Filter ι} (v : ι → E)
    (hv : ∀ L : E →L[ℂ] ℂ, Tendsto (fun t => L (v t)) l (𝓝 0)) :
    Tendsto (fun t => toWeakSpace ℂ E (v t)) l (𝓝 0) := by
  let B := (topDualPairing ℂ E).flip
  have hb : Function.Injective B := by
    intro x y hxy
    refine ext_inner_left ℂ fun z => ?_
    exact DFunLike.congr_fun hxy (InnerProductSpace.toDual ℂ E z)
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto B hb).mpr fun L => ?_
  change Tendsto (fun t => L (v t)) l (𝓝 (L 0))
  rw [map_zero]
  exact hv L

theorem weak_zero (s : Time) (c : Time → ℂ) (hc : ∀ t, ‖c t‖ = 1) (x : fixed) :
    Tendsto (fun t => toWeakSpace ℂ fixed (c t • evolve s t x)) atBot (𝓝 0) :=
  to_weak_zero _ (weak_dual s c hc x)

variable {ι : Type} {l : Filter ι} {τ : ι → Time} (hτ : Tendsto τ l atBot)
  (s : Time) (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1)
include hτ hc

theorem weak_along (x y : fixed) :
    Tendsto (fun i => ⟪c i • evolve s (τ i) x,y⟫_ℂ) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [inner_smul_left,norm_mul,RCLike.norm_conj,hc,one_mul,Function.comp_def] using
    tendsto_zero_iff_norm_tendsto_zero.mp ((weak_physical s x y).comp hτ)

theorem distance_sq (x y : fixed) :
    Tendsto (fun i => ‖c i • evolve s (τ i) x - y‖^2) l (𝓝 (‖x‖^2 + ‖y‖^2)) := by
  have hr : Tendsto (fun i => (⟪c i • evolve s (τ i) x,y⟫_ℂ).re) l (𝓝 0) := by
    simpa only [Function.comp_def,Complex.zero_re] using
      Complex.continuous_re.continuousAt.tendsto.comp (weak_along hτ s c hc x y)
  have he (i : ι) : ‖c i • evolve s (τ i) x - y‖^2 =
      ‖x‖^2 - 2 * (⟪c i • evolve s (τ i) x,y⟫_ℂ).re + ‖y‖^2 := by
    rw [norm_sub_sq (𝕜 := ℂ),norm_smul,hc,one_mul,LinearIsometryEquiv.norm_map]
    rfl
  simp_rw [he]
  simpa only [mul_zero,sub_zero] using
    ((hr.const_mul 2).const_sub (‖x‖^2)).add_const (‖y‖^2)

theorem no_strong [l.NeBot] {x : fixed} (hx : x ≠ 0) (y : fixed) :
    ¬ Tendsto (fun i => c i • evolve s (τ i) x) l (𝓝 y) := by
  intro hy
  have hz : Tendsto (fun i => ‖c i • evolve s (τ i) x - y‖^2) l (𝓝 0) := by
    simpa using (hy.sub_const y).norm.pow 2
  have he := tendsto_nhds_unique (distance_sq hτ s c hc x y) hz
  exact (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
    (sq_nonneg ‖y‖))) he

theorem no_vacuum_limit [l.NeBot] (y : fixed) :
    ¬ Tendsto (fun i => c i • state s (τ i)) l (𝓝 y) :=
  no_strong hτ s c hc vacuum_ne_zero y

theorem no_weak_unitary [l.NeBot] (A : Op fixed) :
    ¬ ∀ x y : fixed, Tendsto (fun i => ⟪c i • evolve s (τ i) x,y⟫_ℂ) l
      (𝓝 ⟪A x,y⟫_ℂ) := by
  intro ha
  have he := tendsto_nhds_unique (ha vacuum (A vacuum)) (weak_along hτ s c hc vacuum (A vacuum))
  rw [A.inner_map_map,inner_self_eq_zero] at he
  exact vacuum_ne_zero he

omit hτ hc in
theorem no_continuous_extension (s : Time) (c : Time → ℂ) (hc : ∀ t, ‖c t‖ = 1)
    {x : fixed} (hx : x ≠ 0) (F : ℝ → fixed)
    (hF : ∀ t : Time, F t.val = c t • evolve s t x) :
    ¬ ContinuousWithinAt F (Ici 0) 0 := by
  intro h
  have he := (h.mono Ioi_subset_Ici_self).tendsto.comp time_limit
  apply no_strong tendsto_id s c hc hx (F 0)
  simpa only [Function.comp_def,id_eq,hF] using he

#print axioms weak_zero
#print axioms distance_sq
#print axioms no_strong
#print axioms no_vacuum_limit
#print axioms no_weak_unitary
#print axioms no_continuous_extension
end ADM.Gowdy.Singular
