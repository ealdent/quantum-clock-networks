import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import SignalInfo.Extension.Regularized

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {X Y : CMat E} {A B : ℕ → CMat E}

omit [DecidableEq E] in
theorem limTrace (h : Tendsto A atTop (𝓝 X)) :
    Tendsto (fun m => (A m).trace.re) atTop (𝓝 X.trace.re) :=
  ((Complex.continuous_re.comp (continuous_id (X := CMat E)).matrix_trace).tendsto _).comp h

theorem limFun [Nonempty E] (h : Tendsto A atTop (𝓝 X)) (x : X.PosSemidef)
    (a : ∀ m, (A m).PosSemidef) (f : ℝ → ℝ) (c : Continuous f) :
    Tendsto (fun m => cfc f (A m)) atTop (𝓝 (cfc f X)) := by
  letI : CStarAlgebra (CMat E) := {}
  have sub (M : CMat E) (r : ℝ) (l : ‖M‖ ≤ r) :
      spectrum ℝ M ⊆ Metric.closedBall 0 r := fun _ u => Metric.mem_closedBall.mpr
        (by rw [dist_zero_right];exact (spectrum.norm_le_norm_of_mem u).trans l)
  have m : ‖X‖ < ‖X‖ + 1 := by linarith
  exact h.cfc (isCompact_closedBall 0 (‖X‖ + 1)) f
    ((h.norm.eventually (gt_mem_nhds m)).mono fun i hi => sub _ _ hi.le)
    (Eventually.of_forall fun i => (a i).isHermitian.isSelfAdjoint)
    (sub X _ m.le) x.isHermitian.isSelfAdjoint c.continuousOn

theorem relativeLower [Nonempty E] (x : X.PosSemidef) (y : Y.PosSemidef)
    (s : ∀ v, Y *ᵥ v = 0 → X *ᵥ v = 0)
    (a : ∀ m, (A m).PosSemidef) (b : ∀ m, (B m).PosSemidef)
    (u : ∀ m v, B m *ᵥ v = 0 → A m *ᵥ v = 0)
    (l : Tendsto A atTop (𝓝 X)) (k : Tendsto B atTop (𝓝 Y))
    {L : ℝ} (bound : ∀ m, relative (a m) (b m) ≤ L) :
    relative x y ≤ L := by
  classical
  let f (i : E) := if y.isHermitian.eigenvalues i = 0 then 1 else y.isHermitian.eigenvalues i
  obtain ⟨i,_,h⟩ := exists_min_image univ f univ_nonempty
  have p : 0 < f i := by
    unfold f
    split
    · exact zero_lt_one
    · exact lt_of_le_of_ne (y.eigenvalues_nonneg _) (Ne.symm ‹_›)
  have g : Continuous (logCut (f i)) :=
    (continuous_const.max continuous_id).log (fun t => (p.trans_le (le_max_left _ _)).ne')
  have e := (regularize x y s (f i)).2 fun j ne => by simpa [f,ne] using h j (mem_univ j)
  rw [← e]
  have t : Tendsto (fun m => approxD (f i) (A m) (B m)) atTop (𝓝 (approxD (f i) X Y)) :=
    (((limTrace (limFun l x a _ Real.continuous_mul_log)).sub
      (limTrace (l.mul (limFun k y b _ g)))).sub (limTrace l)).add (limTrace k)
  exact le_of_tendsto' t fun m => ((regularize (a m) (b m) (u m) _).1).trans (bound m)

end SignalRead.Extension
