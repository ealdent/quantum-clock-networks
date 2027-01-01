import SplitLimitReplace
import SplitLimitOscillator
import SplitLimitSpatialTree

/-!
Grid rotations may be followed by a fresh choice of displacements and radii.
In independent oscillator variables, every fixed bracket tree has polynomial
representatives with convergent coefficients.
-/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

/-- A different bounded integer displacement is allowed at each refinement. -/
def Near.bounded (k : ℕ → Offset) (C : ℝ) (h : ∀ n i, |(k n i : ℝ)| ≤ C) : Near where
  steps := k
  small := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hv : Tendsto (fun n => mesh n * C) atTop (𝓝 0) := by
      simpa only [zero_mul] using mesh_zero.mul_const C
    refine squeeze_zero_norm (fun n => ?_) hv
    rw [Real.norm_eq_abs, offset, abs_mul, abs_of_pos (mesh_pos n)]
    exact mul_le_mul_of_nonneg_left (h n i) (mesh_pos n).le

variable {κ σ : Type} [Fintype κ] [DecidableEq κ]

/-- After transforming axes, profiles and sites, an independent choice of
the allowed shifts and radii still gives the same classical limit. -/
theorem Spatial.rotated_gap (ρ : Spatial) (s t : Tree κ) (h : s.erase = (ρ.tree t).erase)
    (x : κ × Bool → R) :
    Tendsto (fun n => s.grid n (restrict n (fun j => ρ.pull (x j))) -
      t.grid n (restrict n x)) atTop (𝓝 0) := by
  have he : s.continuum = (ρ.tree t).continuum := by
    rw [← s.continuum_erase, h, Tree.continuum_erase]
  simpa only [← ρ.config_restrict, ρ.grid_cov] using Tree.grid_gap he (fun j => ρ.pull (x j))

namespace Labels
open MvPolynomial

theorem canonical_inverse (j : σ × Bool) : subst oscillator (canonical j) = X j := by
  obtain ⟨i,b⟩ := j
  cases b with
  | false =>
    simp only [canonical, Bool.false_eq_true, if_false, map_mul, map_add, subst_C, subst_X,
      oscillator, if_true]
    calc
      _ = (2 * C scale ^ 2) * X (i,false) := by ring
      _ = _ := by rw [scale_rule, one_mul]
  | true =>
    simp only [canonical, Bool.false_eq_true, if_false, map_mul, map_sub, map_neg, subst_C,
      subst_X, oscillator, if_true]
    calc
      _ = -(C Complex.I)^2 * (2 * C scale ^ 2) * X (i,true) := by ring
      _ = _ := by rw [scale_rule, imaginary_rule]; ring

def labels (z : σ × Bool → ℝ) (j : σ × Bool) : ℂ :=
  MvPolynomial.eval (onReal z) (oscillator j)

theorem evaluate (p : MvPolynomial (σ × Bool) ℝ) (z : σ × Bool → ℝ) :
    MvPolynomial.eval (labels z) (aeval canonical p) = (MvPolynomial.eval z p : ℂ) := by
  unfold labels
  rw [← subst_lift, ← eval_subst oscillator (onReal z), recover canonical_inverse, eval_lift]

end Labels

/-- The grid and continuum polynomials use independent creation and
annihilation variables. Any other pair with these values is covered by
`Tree.label_limit` and `Labels.oscillator_inverse`. -/
theorem Tree.oscillator_limit [Fintype σ] (t : Tree κ) (x : κ × Bool → R)
    (v : σ × Bool → κ × Bool → R) :
    ∃ (P : ℕ → MvPolynomial (σ × Bool) ℂ) (Q : MvPolynomial (σ × Bool) ℂ),
      (∀ n z, MvPolynomial.eval (Labels.labels z) (P n) =
        (t.grid n (restrict n (probe x v z)) : ℂ)) ∧
      (∀ z, MvPolynomial.eval (Labels.labels z) Q = (t.continuum (probe x v z) : ℂ)) ∧
      (∀ d, Tendsto (fun n => MvPolynomial.coeff d (P n)) atTop (𝓝 (MvPolynomial.coeff d Q))) := by
  obtain ⟨p,q,hp,hq⟩ := t.probe_polys x v
  refine ⟨fun n => MvPolynomial.aeval Labels.canonical (p n),
    MvPolynomial.aeval Labels.canonical q, ?_, ?_, ?_⟩
  · intro n z
    rw [Labels.evaluate, hp]
  · intro z
    rw [Labels.evaluate, hq]
  · intro d
    exact t.complex_coeff_limit x v tendsto_id (Eventually.of_forall hp) hq Labels.canonical d

#print axioms Near.bounded
#print axioms Spatial.rotated_gap
#print axioms Labels.canonical_inverse
#print axioms Labels.evaluate
#print axioms Tree.oscillator_limit
#print axioms Tree.limit
#print axioms Tree.coord_limit
#print axioms Tree.label_limit
#print axioms Tree.continuum_of_rays
#print axioms Tree.extraction_gap
#print axioms Spatial.grid_cov

end ADM.SplitLimit
