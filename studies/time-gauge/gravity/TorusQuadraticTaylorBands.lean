import TorusQuadraticBridgeBase

/-! # Summing the weak-chart radial derivative over all physical bands -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open LatticeAtlas (site coefficient)
open TensorForm (Index)
open TorusAtlas (Atlas Ball Coord weakCoord weaken wave shearUnit modeUnit X P)
open TorusAtlas.Clip (Window domain)
variable {s c a t : ℝ} {u : Atlas s c} {d : ChartState}
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 900000

private def regroup : Site × Fin 2 ≃ Index :=
  ⟨fun p => idx p.1 p.2, fun i => (site i,i.2.2), fun _ => rfl, fun _ => rfl⟩

private def bandTerm (D : Coord →L[ℝ] ℝ) (x : Coord) (b : Band) :=
  ∑ k : Fin 2, bandRead x b k * D (basisBand b k)

/-- Weak chart factorization removes the singular part of the dual on the
supremum norm sequence space. Both quadratures at a site are grouped first. -/
private theorem radial_sum (D : Coord →L[ℝ] ℝ) (x : Coord) :
    Tendsto (fun R => bandTotal R (bandTerm (D.comp weakCoord) x))
      atTop (𝓝 (D (weakCoord x))) := by
  have h := regroup.hasSum_iff.mpr (TorusAtlas.weak_pair D x.2)
  have hs : HasSum (fun i : Site => bandTerm (D.comp weakCoord) x (.inr i))
      (D (weakCoord (0,x.2))) := h.prod_fiberwise fun i => hasSum_fintype _
  have he : (∑ g, bandTerm (D.comp weakCoord) x (.inl g)) = D (weakCoord (x.1,0)) := by
    simpa only [bandTerm,Fin.sum_univ_two,bandRead,basisBand,if_true,
      if_neg (by decide : (1:Fin 2) ≠ 0), zero_mul,add_zero,TorusAtlas.Project.means]
      using (TorusAtlas.Project.shear_sum (D.comp weakCoord) x.1).symm
  simp only [bandTotal,he]
  have hl := (show Tendsto _ atTop _ from hs).const_add (D (weakCoord (x.1,0)))
  rw [← map_add,← map_add,show ((x.1,0) : Coord) + (0,x.2) = x by simp] at hl
  exact hl

private def bothTerm (L : Differential) (d : ChartState) (b : Band) :=
  bandTerm (L.comp X) d.2.1 b + bandTerm (L.comp P) d.2.2 b

private theorem both_sum (M : Differential) (d : ChartState) :
    Tendsto (fun R => bandTotal R (bothTerm (M.comp weaken) d))
      atTop (𝓝 (M (weaken (0,d.2)))) := by
  have h := (radial_sum (M.comp X) d.2.1).add (radial_sum (M.comp P) d.2.2)
  have ex : (M.comp X).comp weakCoord = (M.comp weaken).comp X := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply,TorusAtlas.X_weak]
  have ep : (M.comp P).comp weakCoord = (M.comp weaken).comp P := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply,TorusAtlas.P_weak]
  rw [ex,ep,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ← TorusAtlas.X_weak,← TorusAtlas.P_weak,← map_add,← map_add,
    show X d.2.1 + P d.2.2 = (0,d.2) by
      change ((0,d.2.1,0) : ChartState) + (0,0,d.2.2) = _
      simp] at h
  refine h.congr fun R => ?_
  simp only [bothTerm,bandTotal,Finset.sum_add_distrib]
  ring

private theorem both_bound (L : Differential) (d : ChartState) (b : Band) :
    |bothTerm L d b| ≤ sizeTT d * magBand L b := by
  simp only [bothTerm,bandTerm,Fin.sum_univ_two,magBand,posBand,momBand,mul_add]
  refine (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ?_ ?_))
    ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (bandRead_size d b 0).1 (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (bandRead_size d b 1).1 (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (bandRead_size d b 0).2 (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (bandRead_size d b 1).2 (abs_nonneg _)

/-- Radial testing against the physical comoving norm. The bound comes from
the fourth inverse power on the three-dimensional frequency lattice. -/
theorem radial_bound (L : Differential) (hw : ∃ M : Differential, L = M.comp weaken)
    {B : ℝ} (hB : 0 ≤ B) (hm : ∀ b, magBand L b ≤ B / bandFreq b ^ 4)
    (d : ChartState) :
    |L (0,d.2)| ≤ sizeTT d * B * (5 + ∑' i, summand i) := by
  obtain ⟨M,rfl⟩ := hw
  refine le_of_tendsto' (both_sum M d).abs ?_
  intro R
  have h := bandTotal_abs (f:=bothTerm (M.comp weaken) d) (g:=fun _ => 0)
    (r:=sizeTT d * B) (c₀:=fun b => 1 / bandFreq b ^ 4) R fun b => by
      rw [sub_zero]
      refine (both_bound _ _ _).trans ((mul_le_mul_of_nonneg_left (hm b)
        (sizeTT_nonneg _)).trans_eq ?_)
      ring
  rw [show bandTotal R (fun _ => 0) = 0 by simp [bandTotal],sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_bandFreq R) (mul_nonneg (sizeTT_nonneg _) hB))

#print axioms radial_bound
end ADM.Quantum.Osgood.Quadratic
