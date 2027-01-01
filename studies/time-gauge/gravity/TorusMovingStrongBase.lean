import TorusMovingControl
import TorusMotionComplement
import TorusMovingScalarPair

/-! # Strong estimates for the moving trace and divergence

Both the momentum and its secant satisfy a trace equation of the same
form. The secant uses the metric at the second reference point and a
source involving only the first momentum.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Ball)
open TorusLapse (Cap)
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c C K : ℝ} {u : Atlas s c} {d z d' z' : Input}

namespace Strong

variable {A A' B B' q q' : Tensor R} {D D' : R}

/-- The only scale coefficients used are a positive function, its reciprocal
and the Lipschitz constant of the first function. -/
theorem scales (s : ℝ) :
    ∃ E : ℝ, 1 ≤ E ∧
      (∀ᶠ z in 𝓝 (center s), exp (-(2*z.1)) ≤ E ∧ exp (2*z.1) ≤ E) ∧
      (∀ᶠ p in 𝓝 (center s,center s),
        |exp (-(2*p.1.1)) - exp (-(2*p.2.1))| ≤ E * ‖p.1-p.2‖) := by
  let σ (z : Input) := exp (-(2*z.1))
  let τ (z : Input) := exp (2*z.1)
  have hσ : ContDiffAt ℝ 1 σ (center s) := by unfold σ; fun_prop
  have hτ : ContinuousAt τ (center s) := by unfold τ; fun_prop
  obtain ⟨L,U,hU,hL⟩ := hσ.exists_lipschitzOnWith
  let r := max (σ (center s)) (τ (center s))
  let E := max (max 1 (L : ℝ)) (r+1)
  have hE : r < E := (lt_add_one r).trans_le (le_max_right _ _)
  refine ⟨E,(le_max_left _ _).trans (le_max_left _ _),?_,?_⟩
  · have hs : σ (center s) < E := (le_max_left _ _).trans_lt hE
    have ht : τ (center s) < E := (le_max_right _ _).trans_lt hE
    filter_upwards [hσ.continuousAt.eventually (gt_mem_nhds hs),
      hτ.eventually (gt_mem_nhds ht)] with z hz ht'
    exact ⟨le_of_lt hz,le_of_lt ht'⟩
  · rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod hU hU] with p hp
    have h := hL.dist_le_mul _ hp.1 _ hp.2
    rw [Real.dist_eq,dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _))

/-- Passing to the flat trace adds only the small metric error. -/
theorem flat_trace (hq : ∀ x, Cap x (q - delta) (1/256000))
    (ha : ∀ x, Cap x A (1/144)) (hs : pair q B = pair A B + D) :
    L (pair delta B) ≤ M B / 8 + L D := by
  have ht : ∀ x, Cap x (A - (q - delta)) (1/72) :=
    fun x => ((ha x).minus (hq x)).le (by norm_num)
  have he : pair delta B = pair (A - (q - delta)) B + D := by
    rw [sub_pair,sub_pair,hs]
    abel
  rw [he]
  exact (L_add _ _).trans (add_le_add ((gauge_pair_cap ht B).trans_eq (by ring)) le_rfl)

/-- A change of trace coefficient multiplies the original momentum, so it
does not affect the term to be absorbed in the secant estimate. -/
theorem trace_sub (hs' : pair q' B' = pair A' B' + D')
    (hs : pair q B = pair A B + D) :
    pair q' (B'-B) = pair A' (B'-B) +
      (D'-D + pair ((A'-A) - (q'-q)) B) := by
  rw [pair_sub,pair_sub,sub_pair,sub_pair,sub_pair,hs',hs]
  abel

/-- Absorb the trace and divergence simultaneously. There is no division
by a norm of the displacement, the free part or the momentum. -/
theorem shifted {r e : ℝ} (hr : 0 ≤ r)
    (hb : M B ≤ 2 * (L (pair delta B) + W (divT chart B) + r))
    (hq : ∀ x, Cap x (q - delta) (1/256000))
    (ha : ∀ x, Cap x A (1/144)) (hs : pair q B = pair A B + D)
    (hw : W (divT chart B) ≤ M B / 8 + e) :
    M B + W (divT chart B) ≤ 6 * (L D + e + r) := by
  linarith only [hb,flat_trace hq ha hs,hw,L_nonneg D,hr,M_nonneg B]

theorem h1_le (X : Tensor R) : H1 X ≤ H2 X := le_add_of_nonneg_right (J_nonneg X)

theorem displacement_le (d z : Input) : H2 (displacement d z) ≤ strength d z :=
  le_add_of_nonneg_right (M_nonneg _)

theorem free_le (d z : Input) : M (free d z) ≤ strength d z :=
  le_add_of_nonneg_left (H2_nonnegative _)

theorem strength_nn (d z : Input) : 0 ≤ strength d z :=
  (M_nonneg _).trans (free_le d z)

#print axioms scales
#print axioms flat_trace
#print axioms trace_sub
#print axioms shifted
#print axioms h1_le
#print axioms displacement_le
#print axioms free_le
#print axioms strength_nn

end Strong
end ADM.Quantum.Motion.Moving
