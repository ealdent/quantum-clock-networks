import ScaleTTPairBlocks

/-! # Two explicit choices of circular frame -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeChart Bargmann
open LatticeTT (freqSq freq)
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 970000


variable {S : Finset Site} {s c r t : ℝ}

/-- The frame whose quadratic Hamiltonian has zero creation pair at scale r. -/
def Frame.instant (r unit : ℝ) (hu : 0 < unit) : Frame where
  width i := Real.exp r * Real.sqrt (freq i.1.val / 2)
  pos i := mul_pos (Real.exp_pos r) (Real.sqrt_pos.mpr (half_pos (pair_freq_pos i)))
  unit := unit
  positive := hu

/-- The squared widths here are twice those of the instantaneous frame. -/
def Frame.wide (r unit : ℝ) (hu : 0 < unit) : Frame where
  width i := Real.exp r * Real.sqrt (freq i.1.val)
  pos i := mul_pos (Real.exp_pos r) (Real.sqrt_pos.mpr (pair_freq_pos i))
  unit := unit
  positive := hu

variable (unit : ℝ) (hu : 0 < unit)

theorem Frame.instant_width (r : ℝ) (i : Site) :
    (Frame.instant r unit hu).width i ^ 2 = Real.exp r ^ 2 * freq i.1.val / 2 := by
  rw [Frame.instant,mul_pow,Real.sq_sqrt (half_pos (pair_freq_pos i)).le]
  ring

theorem Frame.wide_width (r : ℝ) (i : Site) :
    (Frame.wide r unit hu).width i ^ 2 = Real.exp r ^ 2 * freq i.1.val := by
  rw [Frame.wide,mul_pow,Real.sq_sqrt (pair_freq_pos i).le]

theorem Frame.wide_pair (r : ℝ) (i : Site) :
    (Frame.wide r unit hu).pairAmplitude r i =
      -(3 * unit^2 * freq i.1.val / (4 * Real.exp r)) := by
  have hk := pair_freq_pos i
  have ha := Real.exp_pos r
  rw [Frame.pairAmplitude,Frame.wide_width,← LatticeTT.freq_sq]
  change unit^2 * _ = _
  field_simp
  ring

theorem Frame.instant_pair (r t : ℝ) (i : Site) :
    (Frame.instant r unit hu).pairAmplitude t i =
      unit^2 * freq i.1.val / (2 * Real.exp r) *
        (Real.exp (t-r) - (Real.exp (t-r) ^ 3)⁻¹) := by
  have hk := pair_freq_pos i
  have ha := Real.exp_pos r
  have ht := Real.exp_pos t
  rw [Frame.pairAmplitude,Frame.instant_width,← LatticeTT.freq_sq,Real.exp_sub]
  change unit^2 * _ = _
  field_simp
  ring

variable (u : LatticeChart.Chart S s c)

theorem matrix_low_instant (h : Inside s u.t ((r,0,0) : Input S))
    (μ : Occ S) (hm : μ.card ≤ 2) : matrix (Frame.instant r unit hu) u r μ 0 = 0 :=
  matrix_low_zero _ u h (fun _ => Frame.instant_width unit hu r _) μ hm

theorem matrix_one_instant (h : Inside s u.t ((r,0,0) : Input S)) (i j : Mode S) :
    matrix (Frame.instant r unit hu) u r {i} {j} =
      if i = j then Complex.ofReal (unit^2 * freq i.1.val.1.val / Real.exp r) else 0 :=
  matrix_one_diagonal _ u h (fun _ => Frame.instant_width unit hu r _) i j

theorem matrix_pair_wide (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S) :
    matrix (Frame.wide r unit hu) u r {(i,true),(i,false)} 0 =
      Complex.ofReal (-(3 * unit^2 * freq i.val.1.val / (4 * Real.exp r))) := by
  rw [matrix_pair_eq _ u h,Frame.wide_pair]

theorem matrix_pair_wide_ne (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S) :
    matrix (Frame.wide r unit hu) u r {(i,true),(i,false)} 0 ≠ 0 := by
  rw [matrix_pair_wide unit hu u h,Complex.ofReal_ne_zero,neg_ne_zero]
  have hk := pair_freq_pos i.val
  positivity

#print axioms Frame.instant_pair
#print axioms matrix_low_instant
#print axioms matrix_one_instant
#print axioms matrix_pair_wide
#print axioms matrix_pair_wide_ne
end ADM.Quantum.ScaleTT
