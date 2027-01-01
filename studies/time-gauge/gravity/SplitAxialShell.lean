import SplitJetRestriction
import SplitAxialData
import SplitAxialShiftTest

/-! # A shared nonzero momentum branch and the smooth-jet obstruction -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
open Dispersion (Axial)
open Laplace (normalEdge)
open NodeShift (spatial DS)
variable {n : ℕ} {p t : ℝ} {a b v : Cell n → ℝ}

/-- All lapse and shift tests on one finite set of nodes. -/
def OnGrid (z : Raw n) : Prop :=
  (∀ f, (grid n (normal f)).eval z = 0) ∧
  (∀ f, (grid n (normalEdge f)).eval z = 0) ∧
  (∀ X, (grid n (spatial X)).eval z = 0)

theorem onGrid (hp : p ≠ 0) (ha : Axial a) (hb : Axial b) (t : ℝ) :
    OnGrid (data p a b t) :=
  ⟨grid_normal hp a b t,grid_normalEdge hp a b t,spatial_data p ha hb t⟩

theorem onGrid_iff (hp : p ≠ 0) (ha : Axial a) (hb : Axial b) (t : ℝ) :
    OnGrid (general p v a b t) ↔ t = 0 ∨ v = transverse p a b := by
  refine ⟨fun h => (grid_normal_iff hp v a b t).mp h.1, ?_⟩
  rintro (rfl|rfl)
  · have he : general p v a b 0 = data p a b 0 := by
      funext z
      simp only [data,general,zero_mul]
    rw [he]
    exact onGrid hp ha hb _
  exact onGrid hp ha hb _

theorem old_response (p : ℝ) (a b : Cell n → ℝ) (t : ℝ) (x : Cell n) :
    (grid n (SplitADM.shift (NodeJet.spike x 0 0))).eval (data p a b t) =
      (count n)⁻¹ * (2 * (t * p)) := by
  have hg (y : Cell n) : Three.metricAt (data p a b t) y = delta := by
    funext i j
    simp only [Three.metricAt,flat_data p a b t y i j,flat_data p a b t y j i,delta_sym j i]
    ring
  rw [JetDefect.spike_eval,hg,delta_act,momentumAt_data]
  rfl

theorem old_iff (hp : p ≠ 0) (a b : Cell n → ℝ) (t : ℝ) :
    JetDefect.Enforces (data p a b t) ↔ t = 0 := by
  constructor
  · intro h
    have hh := h (NodeJet.spike (0 : Cell n) 0 0)
    rw [old_response] at hh
    have hz := (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (count_pos n).ne')
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by norm_num))).resolve_right hp
  rintro rfl X
  simp only [Three.BetaTest.read_grid,SplitADM.shift,pairE,read_total,read_mul,read_p,
    momentumAt_data,zero_smul,Pi.zero_apply,zero_mul,sum_const_zero,mul_zero]

#print axioms onGrid
#print axioms onGrid_iff
#print axioms old_response
#print axioms old_iff

end ADM.Split.AxialData
