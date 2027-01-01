import DustProfile
import DustSummed

/-! # The field-dependent direction in the dust consistency equation

The commutator is a convolution of normal deformations with distinct
coefficient weights. It reduces to a spatial motion after summing the
pairs with the same total order. The action of this motion on the clock
is evaluated separately at each metric.
-/
noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler DustSeries Finset
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

def squareWeight (T : R) (n : ℕ) : L :=
  ∑ i ∈ antidiagonal n, weight (B T) i.1 * weight (B T) i.2

def vector (T : R) (z : Q) (f : R) (n : ℕ) : Vec R :=
  region.read z (squareWeight T n) • (g z).metricShift f T

def direction (T : R) (z : Q) (f : R) (n : ℕ) : R :=
  chart.dir (vector T z f n) T

def source (T f : R) : L :=
  region.constant f * B T - region.constant T * dot T f

theorem direction_field (T : R) (z : Q) (f : R) (n : ℕ) :
    direction T z f n = region.read z (squareWeight T n * source T f) := by
  rw [direction, vector, map_mul (region.read z), source, map_sub (region.read z), map_mul (region.read z), map_mul (region.read z),
    Region.read_const, Region.read_const, ← shift_T]
  simp only [Electric.Chart.dir, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

variable (u : Interaction) (Λ : ℝ) (T f : R) (ψ : Wave)

theorem bracket_apply (n : ℕ) :
    DustSeries.bracket (push u Λ T T) (push u Λ T) f n ψ =
      ∑ i ∈ antidiagonal n,
        C u Λ T f (weight (B T) i.1) (weight (B T) i.2) ψ := by
  simp only [DustSeries.bracket, Pi.sub_apply, DustSeries.prod, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, C, sum_sub_distrib, push]
  congr 1
  exact swap_sum n (fun i j => gen u Λ (region.constant f * weight (B T) i)
    (gen u Λ (region.constant T * weight (B T) j) ψ))

theorem bracket_sample (n : ℕ) (z : Q) :
    sample z (DustSeries.bracket (push u Λ T T) (push u Λ T) f n ψ) =
      sample z (spatial (vector T z f n) ψ) := by
  rw [bracket_apply, map_sum]
  exact polarized_sum u Λ T f (weight (B T)) (weight_ultra T) n ψ z

#print axioms direction_field
#print axioms bracket_apply
#print axioms bracket_sample
end ADM.Quantum.Dust
