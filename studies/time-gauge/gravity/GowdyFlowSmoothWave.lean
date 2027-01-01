import GowdyFlowDerivative

/-! # From spatial regularity to joint smoothness of the periodic wave

Each spatial derivative is another classical solution. The wave equation
gives two time derivatives in terms of one time derivative and two spatial
ones. Induction upgrades the whole family and its first time derivatives
together on the open half-plane.
-/
noncomputable section
namespace ADM.Gowdy
open Set Filter
open scoped ContDiff Topology ENat
set_option maxHeartbeats 810000

private theorem derivative_split {f : Field} (hf : Smooth1 f) (p : ℝ × ℝ) (hp : 0 < p.1) :
    fderiv ℝ f p = dt f p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      dx f p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have h := ((hf p hp).differentiableAt le_rfl).hasFDerivAt
  have ht : dt f p = fderiv ℝ f p (1,0) :=
    (h.comp_hasDerivAt p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have hx : dx f p = fderiv ℝ f p (0,1) :=
    (h.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ f p v = dt f p * v.1 + dx f p * v.2
  rw [ht, hx, mul_comm _ v.1, mul_comm _ v.2, ← smul_eq_mul, ← smul_eq_mul, ← map_smul,
    ← map_smul, ← map_add]
  congr 1
  ext <;> simp

private theorem next_order {f : Field} {n : ℕ} (hf : Smooth1 f)
    (ht : ContDiffOn ℝ n (dt f) halfPlane) (hx : ContDiffOn ℝ n (dx f) halfPlane) :
    ContDiffOn ℝ (n + 1 : ℕ) f halfPlane := by
  rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen halfPlane_open]
  refine ⟨fun p hp => ((hf p hp).differentiableAt le_rfl).differentiableWithinAt, by simp, ?_⟩
  exact ((ht.smul (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
    (hx.smul (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)))).congr
      (fun p hp => derivative_split hf p hp)

theorem wave_hierarchy_smooth (u : ℕ → Field) (hc : ∀ k, Smooth2 (u k))
    (hw : ∀ k, Solves (u k)) (hx : ∀ k, ∀ q : ℝ × ℝ, 0 < q.1 → dx (u k) q = u (k+1) q)
    (k : ℕ) : ContDiffOn ℝ ∞ (u k) halfPlane ∧ ContDiffOn ℝ ∞ (dt (u k)) halfPlane := by
  have hh (n i : ℕ) : ContDiffOn ℝ n (u i) halfPlane ∧ ContDiffOn ℝ n (dt (u i)) halfPlane := by
    induction n generalizing i with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero, contDiffOn_zero]
      exact ⟨ContDiffOn.continuousOn (hc i), (hc i).first_t.cont⟩
    | succ n ih =>
      have h₁ : Smooth1 (u i) := fun p hp => ((hc i).at_point p hp).of_le (by norm_num)
      refine ⟨next_order h₁ (ih i).2 ((ih (i+1)).1.congr (hx i)),
        next_order (hc i).first_t ?_ ?_⟩
      · refine ((ih (i+2)).1.sub ((ih i).2.fun_div contDiffOn_fst
          (fun p hp => ne_of_gt (show 0 < p.1 from hp)))).congr ?_
        intro p hp
        change dt (dt (u i)) p = u (i+2) p - dt (u i) p / p.1
        have hw' := hw i p hp
        rw [wave, dx_congr (hx i) p hp, hx (i+1) p hp] at hw'
        linarith
      · refine (ih (i+1)).2.congr ?_
        intro p hp
        exact ((hc i).regular.mixed p hp).symm.trans (dt_congr (hx i) p hp)
  exact ⟨contDiffOn_infty.mpr fun n => (hh n k).1, contDiffOn_infty.mpr fun n => (hh n k).2⟩

namespace Cauchy.Data
variable {s : ℝ} {d : Data} (hd : d.Circle)
    (hg : ContDiff ℝ ∞ d.g) (hp : ContDiff ℝ ∞ d.p) (hs : 0 < s)

include hd hg hp hs

theorem spatial_solution_smooth (k : ℕ) :
    ContDiffOn ℝ ∞ ((d.spatial hg hp k).solution s) halfPlane ∧
    ContDiffOn ℝ ∞ (dt ((d.spatial hg hp k).solution s)) halfPlane :=
  wave_hierarchy_smooth (fun i => (d.spatial hg hp i).solution s)
    (fun i => (d.spatial hg hp i).solution_c2 hs)
    (fun i => (d.spatial hg hp i).solution_wave hs) (dx_spatial_solution hd hg hp hs) k

theorem solution_smooth : ContDiffOn ℝ ∞ (d.solution s) halfPlane := by
  simpa only [spatial_zero] using (spatial_solution_smooth hd hg hp hs 0).1

theorem solution_dt_smooth : ContDiffOn ℝ ∞ (dt (d.solution s)) halfPlane := by
  simpa only [spatial_zero] using (spatial_solution_smooth hd hg hp hs 0).2

theorem solution_dx_smooth : ContDiffOn ℝ ∞ (dx (d.solution s)) halfPlane :=
  (spatial_solution_smooth hd hg hp hs 1).1.congr (iterate_dx_solution hd hg hp hs 1)

end Cauchy.Data

#print axioms wave_hierarchy_smooth
#print axioms Cauchy.Data.spatial_solution_smooth
#print axioms Cauchy.Data.solution_smooth
#print axioms Cauchy.Data.solution_dt_smooth
#print axioms Cauchy.Data.solution_dx_smooth
end ADM.Gowdy
