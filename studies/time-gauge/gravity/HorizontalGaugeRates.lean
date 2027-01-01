import HorizontalGaugeMeter

/-! # An exactly translated label, a fixed one and a moving target -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded
open Quantum Quantum.Forced TorusSpace Wheeler Quantum.HJ
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 2048


def linear (v f : ℝ) := v * (f⁻¹ + 6 + (-3)*f)
def fixedPart (v f : ℝ) := sat (v * v * f)
def target (v f : ℝ) := v * (1 + (-1)*f)

theorem linear_relation {f : ℝ} (hf : 0 < f) (v : ℝ) :
    2 * linear v f + (-2*v*(f⁻¹+3*f)) = 12 * target v f := by
  unfold linear target
  field_simp
  ring

def first (i : I) :=
  metric.v * (reciprocal (metric.q i i) (entry_pos i) + num 6 + num (-3) * metric.q i i)
def second (i : I) := compressed (Kinetic.still i) (by
  intro z x
  simp only [Kinetic.still,map_mul]
  exact mul_pos (mul_pos (vol_pos z x) (vol_pos z x)) (F_pos z i x))
def last (i : I) := metric.v * (1 + num (-1) * metric.q i i)

variable (z : Q) (i : I) (x : Point)

theorem at_first : atQ z x (first i) = linear (vol z x) (F z i x) := by
  simp only [first,map_mul,map_add,at_reciprocal,num_val]; rfl

theorem at_second : atQ z x (second i) = fixedPart (vol z x) (F z i x) := by
  simp only [second,at_compressed,Kinetic.still,map_mul]; rfl

theorem at_last : atQ z x (last i) = target (vol z x) (F z i x) := by
  simp only [last,map_mul,map_one,map_add,num_val]; rfl

theorem dot_first : dotQ z x (push z i) (first i) = -3/4 := by
  simp only [first,dot_mul,dot_add,dot_num,dot_reciprocal,scaled_volume,scaled_entry,
    map_mul,map_add,at_reciprocal,num_val,← show vol z x = atQ z x metric.v from rfl,
    ← show F z i x = atQ z x (metric.q i i) from rfl]
  have hv := vol_pos z x
  have hf := F_pos z i x
  field_simp
  ring

theorem dot_second : dotQ z x (push z i) (second i) = 0 := by
  rw [second,dot_compressed]
  rw [div_eq_zero_iff]
  left
  simp only [Kinetic.still,dot_mul,scaled_volume,scaled_entry,map_mul,
    ← show vol z x = atQ z x metric.v from rfl,← show F z i x = atQ z x (metric.q i i) from rfl]
  have hv := vol_pos z x
  have hf := F_pos z i x
  field_simp
  ring

theorem dot_last : dotQ z x (push z i) (last i) = -sat (F z i x)/4 := by
  simp only [last,dot_mul,dot_add,dot_num,dot_one,scaled_volume,scaled_entry,
    map_mul,map_add,map_one,num_val,sat,← show vol z x = atQ z x metric.v from rfl,
    ← show F z i x = atQ z x (metric.q i i) from rfl]
  have hv := vol_pos z x
  have hf := F_pos z i x
  field_simp
  ring

#print axioms linear_relation
#print axioms dot_first
#print axioms dot_second
#print axioms dot_last
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
