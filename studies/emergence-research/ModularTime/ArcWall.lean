import ModularTime.ArcSlope

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Arc
variable (P : Arc) {x y z : ℝ}

theorem through : Continuous P.wall := continuous_iff_continuousAt.mpr
  fun y => (P.diff y).continuousAt

theorem lower (a : P.a ≤ y) (b : y < P.d) : 0 < P.wall y := by
  have m : StrictAntiOn P.wall (Set.Icc P.a P.d) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) P.through.continuousOn
    intro z e
    rw [interior_Icc] at e
    rw [(P.diff z).deriv]
    exact P.ramp (sub_nonneg.mpr e.1.le) (by have i := e.2;unfold d at i;linarith)
  have h := m (show y ∈ Set.Icc P.a P.d from ⟨a,b.le⟩)
    (Set.right_mem_Icc.mpr (a.trans b.le)) b
  rwa [middle] at h

theorem left (l : 0 ≤ y) (b : y < P.d) : 0 < P.wall y := by
  rcases le_total P.a y with v|v
  · exact P.lower v b
  refine lt_of_lt_of_le (P.lower le_rfl (by unfold d;linarith [P.angle])) ?_
  unfold wall
  rw [sub_self,cos_zero]
  gcongr
  · exact P.radius.le
  exact cos_le_one _

theorem inner (a : P.d < y) (b : y < P.T) : 0 < P.wall y := by
  rcases le_total 0 (P.velocity (y-P.a)) with v|v
  · have m : StrictMonoOn P.wall (Set.Icc P.d y) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) P.through.continuousOn
      intro z h
      rw [interior_Icc] at h
      rw [(P.diff z).deriv]
      have k := h.1
      unfold d at k
      unfold T at b
      exact P.rising (by linarith) (sub_lt_sub_right h.2 _) (by linarith) v
    have e := m (Set.left_mem_Icc.mpr a.le) (Set.right_mem_Icc.mpr a.le) a
    rwa [middle] at e
  have m : StrictAntiOn P.wall (Set.Icc y P.T) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) P.through.continuousOn
    intro z h
    rw [interior_Icc] at h
    rw [(P.diff z).deriv]
    have k := h.2
    unfold T at k
    unfold d at a
    exact P.falling (by linarith) (sub_lt_sub_right h.1 _) (by linarith) v
  have e := m (Set.left_mem_Icc.mpr b.le) (Set.right_mem_Icc.mpr b.le) b
  rwa [tip] at e

theorem results (l : 0 ≤ y) (h : y ≤ P.T) :
    0 ≤ P.wall y ∧ (P.wall y = 0 ↔ y = P.d ∨ y = P.T) := by
  rcases h.eq_or_lt with rfl|u
  · simp
  rcases lt_trichotomy y P.d with k|k|k
  · exact ⟨(P.left l k).le,iff_of_false (P.left l k).ne' (not_or.mpr ⟨k.ne,u.ne⟩)⟩
  · simp [k]
  exact ⟨(P.inner k u).le,iff_of_false (P.inner k u).ne' (not_or.mpr ⟨k.ne',u.ne⟩)⟩

end Arc

end Bandwidth

end ModularTime.Krylov
end
