import SliceConeSpanChord
import SliceReductionFixed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # A translated cell of controlled chord diameter on the probability torus -/
noncomputable section
namespace ADM.Slice.Selector
open Pair MeasureTheory Set
open LocalAction.Torus (chord chord_symm)
open scoped InnerProduct InnerProductSpace Real Topology ENNReal
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1300000

abbrev Tor := Fin 3 → UnitAddCircle
abbrev haar : Measure Tor := volume
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

theorem probability : IsProbabilityMeasure haar := by unfold haar; rw [volume_pi]; infer_instance

/-- Project coordinates of period 2π to the probability torus. -/
def loc (x : X) : Tor := fun i => ↑(x i / (2 * π))

theorem loc_add (x y : X) : loc (x+y) = loc x + loc y := by
  funext i
  simp [loc,add_div]

theorem loc_zero : loc 0 = 0 := by ext i; simp [loc]

theorem loc_continuous : Continuous loc := by
  refine continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp ?_
  exact (continuous_apply i).div_const _

theorem loc_onto : Function.Surjective loc := by
  intro z
  have h (i : Fin 3) : ∃ a : ℝ, (a : UnitAddCircle) = z i :=
    QuotientAddGroup.mk_surjective (z i)
  choose a ha using h
  refine ⟨fun i => a i * (2 * π),?_⟩
  funext i
  simp only [loc,mul_div_cancel_right₀ _ (by positivity : 2 * π ≠ 0),ha]

def cell (δ : ℝ) (x : X) : Set Tor :=
  Set.univ.pi (fun i => Metric.closedBall (loc x i) (δ/(2*π)))

theorem cell_measurable (δ : ℝ) (x : X) : MeasurableSet (cell δ x) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_closedBall

theorem cell_mem {z : Tor} {δ : ℝ} {x : X} :
    z ∈ cell δ x ↔ ∀ i, dist (z i) (loc x i) ≤ δ/(2*π) := by
  simp [cell,Set.mem_pi,Metric.mem_closedBall]

theorem cell_shift (δ : ℝ) (x d : X) (z : Tor) :
    z - loc d ∈ cell δ x ↔ z ∈ cell δ (d+x) := by
  rw [cell_mem,cell_mem,loc_add]
  simp only [Pi.sub_apply,Pi.add_apply,dist_eq_norm,sub_sub]

theorem cell_mass {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (x : X) :
    haar.real (cell δ x) = (δ/π)^3 := by
  have hh : δ / π ≤ 1 := (div_le_one Real.pi_pos).mpr (hu.trans (by linarith [Real.two_le_pi]))
  rw [Measure.real,haar,volume_pi,cell,Measure.pi_pi]
  simp only [AddCircle.volume_closedBall,show 2 * (δ/(2*π)) = δ/π by ring,
    min_eq_right hh,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (show 0 ≤ δ/π by positivity)]

theorem chord_control (x y : X) (i : Fin 3) :
    |Real.sin ((x i-y i)/2)| ≤ π * dist (loc x i) (loc y i) := by
  simp only [dist_eq_norm,loc,← AddCircle.coe_sub,← sub_div,UnitAddCircle.norm_eq]
  let n := round ((x i-y i)/(2*π))
  have he : |Real.sin ((x i-y i)/2)| = |Real.sin ((x i-y i)/2 - n*π)| := by
    rw [Real.sin_sub_int_mul_pi,abs_mul,← Real.norm_eq_abs ((-1:ℝ)^n),norm_zpow,norm_neg,norm_one,one_zpow,one_mul]
  rw [he]
  apply Real.abs_sin_le_abs.trans
  rw [show (x i-y i)/2 - (n:ℝ)*π = π * ((x i - y i)/(2*π) - (n:ℝ)) by
    field_simp, abs_mul,abs_of_pos Real.pi_pos]

theorem cells_disjoint {x y : X} {δ : ℝ} (hs : δ < chord x y) :
    Disjoint (cell δ x) (cell δ y) := by
  apply Set.disjoint_left.mpr
  intro z hx hy
  obtain ⟨i,hi⟩ := LocalAction.Torus.chord_gt_iff.mp hs
  have hd := dist_triangle_left (loc x i) (loc y i) (z i)
  have he : dist (loc x i) (loc y i) ≤ δ/(2*π)+δ/(2*π) := by
    exact hd.trans (add_le_add (cell_mem.mp hx i) (cell_mem.mp hy i))
  have hc := (chord_control x y i).trans (mul_le_mul_of_nonneg_left he Real.pi_pos.le)
  rw [show π * (δ/(2*π)+δ/(2*π)) = δ by field_simp; ring] at hc
  exact hi.not_ge hc

#print axioms probability
#print axioms loc_onto
#print axioms cell_mass
#print axioms cells_disjoint
end ADM.Slice.Selector
