import Formal.ClockOddPeakFold

/-!
Orthogonality of the finite Fourier modes kills every lower harmonic of the folded distribution. The harmonic of order equal to the polygon size is one at each vertex.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPeak
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddLag (moment First)
open UnitaryClock (Model)
open Filter Topology
variable {X : Type} [Fintype X] {p q f g c r : X → ℝ}
variable {d m k n j : ℕ} {t a b : ℝ}
open Real (cos sin arccos)
open scoped Real
open scoped ComplexConjugate
variable {θ : X → ℝ} {R : ℝ}

theorem circle (a : 0 < n) (b : n < m) :
    ∑ i ∈ Finset.range m, cos (n * angle m i) = 0 := by
  have t := BandClock.characters (Nat.zero_lt_of_lt b) b
  have q := congrArg Complex.re t
  rw [if_neg a.ne,Complex.re_sum,Complex.zero_re] at q
  rw [← Fin.sum_univ_eq_sum_range (fun i => cos (n * angle m i))]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) q
  rw [pow_zero,map_one,one_mul,BandClock.node,BandClock.root,ToneRead.power,
    ToneRead.power,(ToneRead.components _).1,angle]

theorem cancel (a : 0 < n) (b : n < 2*k+1) :
    ∑ i, law k i * cos (n * angles k i) = 0 := by
  unfold angles
  rw [folded k (fun i => cos (n * angle (2*k+1) i)) (symmetry k n),circle a b,zero_div]

theorem peak (k : ℕ) :
    ∑ i, law k i * cos (((2*k+1:ℕ):ℝ)*angles k i) = 1 := by
  have e (i : Fin (k+1)) : ((2*k+1:ℕ):ℝ)*angles k i = i.val * (2*π) := by
    rw [angles,angle,mul_left_comm,BandClock.tick,
      mul_div_cancel₀ _ (by positivity : ((2*k+1:ℕ):ℝ) ≠ 0)]
  simp only [e,Real.cos_nat_mul_two_pi,mul_one,normalized]

theorem low (k j : ℕ) (b : j < k) :
    OddLag.moment (law k) (cosLevels (angles k)) (2*j+1) = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have a : Quiet (law k) (cosLevels (angles k)) j :=
      fun i t => ih i t (t.trans b)
    have q := identity a
    rw [cancel (by omega) (by omega)] at q
    exact (mul_eq_zero.mp q.symm).resolve_left (by positivity)

theorem exact_moment (k : ℕ) :
    OddLag.moment (law k) (cosLevels (angles k)) (2*k+1) = 1/(2:ℝ)^(2*k) := by
  have r := identity (p:=law k) (θ:=angles k) (k:=k) (low k)
  rw [eq_div_iff (by positivity),mul_comm,← r,peak]

end ClockNetwork.OddPeak
