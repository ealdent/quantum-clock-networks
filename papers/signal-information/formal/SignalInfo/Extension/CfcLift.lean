import SignalInfo.Extension.PairLimit

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {b : HilbertBasis ℕ ℂ H} {X Y : H →L[ℂ] H}

theorem liftCfc (b : HilbertBasis ℕ ℂ H) {m : ℕ} {M : CMat (Fin m)}
    (a : M.PosSemidef) {f : ℝ → ℝ} (h : Continuous f) (z : f 0 = 0) :
    liftHom b m (cfc f M) = cfc f (liftHom b m M) := by
  have c : Continuous (liftHom b m) := by
    let l : CMat (Fin m) →ₗ[ℂ] (H →L[ℂ] H) :=
      { toFun := liftHom b m
        map_add' := map_add _
        map_smul' := map_smul _ }
    exact l.continuous_of_finiteDimensional
  have sa : IsSelfAdjoint (liftHom b m M) := by
    rw [isSelfAdjoint_iff,← map_star,a.isHermitian.isSelfAdjoint.star_eq]
  simpa only [cfcₙ_eq_cfc h.continuousOn z] using
    (liftHom b m).map_cfcₙ f M h.continuousOn z c a.isHermitian.isSelfAdjoint sa

theorem cfcLimit (y : 0 ≤ Y) (s : HS b (CFC.sqrt Y)) {f : ℝ → ℝ}
    (h : Continuous f) (z : f 0 = 0) :
    Tendsto (fun m => liftHom b m (cfc f (cornerOp b Y m))) atTop (𝓝 (cfc f Y)) := by
  haveI : Nontrivial H := ⟨b 0,0,b.orthonormal.ne_zero 0⟩
  have sub (M : H →L[ℂ] H) (r : ℝ) (l : ‖M‖ ≤ r) :
      spectrum ℝ M ⊆ Metric.closedBall 0 r := fun _ u => Metric.mem_closedBall.mpr
        (by rw [dist_zero_right];exact (spectrum.norm_le_norm_of_mem u).trans l)
  have m : ‖Y‖ < ‖Y‖ + 1 := by linarith
  have sa (k) : IsSelfAdjoint (liftHom b k (cornerOp b Y k)) := by
    have a : (cornerOp b Y k).PosSemidef := sectionPos y _
    rw [isSelfAdjoint_iff,← map_star,a.isHermitian.isSelfAdjoint.star_eq]
  have t := normLimit y s
  refine (t.cfc (isCompact_closedBall (0:ℝ) (‖Y‖+1)) f
    ((t.norm.eventually (gt_mem_nhds m)).mono fun i hi => sub _ _ hi.le)
    (Eventually.of_forall sa) (sub Y _ m.le) ((nonneg_iff_isPositive _).mp y).isSelfAdjoint
    h.continuousOn).congr' (Eventually.of_forall fun k => ?_)
  exact (liftCfc b (sectionPos y _) h z).symm

theorem weightedLimit (x : 0 ≤ X) (y : 0 ≤ Y) (s : HS b (CFC.sqrt X))
    (t : HS b (CFC.sqrt Y)) {f : ℝ → ℝ} (h : Continuous f) (z : f 0 = 0) :
    Tendsto (fun m => (cornerOp b X m * cfc f (cornerOp b Y m)).trace.re)
      atTop (𝓝 (diagTrace b (cfc f Y * X))) := by
  simpa only [liftPair] using pairLimit x s (cfcLimit y t h z)

end SignalRead.Extension
