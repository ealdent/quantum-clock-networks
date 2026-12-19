import Formal.ClockToleranceSecond

/-!
Closed formula for the best normalized table. Perfect
success is equivalent to a squared radius of at least one.
The rest of the proof relates this limit to a commutator.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

def curve (n q : ℝ) :=
  if q ≤ kink n then low n q else if q ≤ 1 then high n q else 1
def identity (n : ℝ) : Scheme n :=
  ⟨1,0,0,zero_le_one,le_rfl,le_rfl,by ring⟩

variable {n q : ℝ} (h : 0 < n)
include h
theorem capped (v : 1 ≤ q) : highest n q 1 := by
  have z : (identity n).cost = 1 := by norm_num [Scheme.cost,Scheme.x,Scheme.y,identity,disk]
  refine ⟨⟨_,z.le.trans v,rfl⟩,?_⟩
  rintro _ ⟨s,_,rfl⟩
  exact s.max_hit h.le

theorem scalar (k : 0 ≤ q) : highest n q (curve n q) := by
  unfold curve
  split
  next a => exact radial h k a
  next a =>
    split
    next b => exact boundary h (le_of_not_ge a) b
    next b => exact capped h (le_of_not_ge b)

theorem perfect_iff (k : 0 ≤ q) : curve n q = 1 ↔ 1 ≤ q := by
  constructor
  · intro g
    obtain ⟨s,e,f⟩ := (scalar h k).1
    have t := f.trans g
    have z : 2*n*s.near + n^2*s.far = 0 := by linarith only [s.total,t]
    obtain ⟨x,y⟩ := (add_eq_zero_iff_of_nonneg
      (mul_nonneg (by positivity : 0 ≤ 2*n) s.near_nn)
      (mul_nonneg (sq_nonneg n) s.far_nn)).mp z
    have a := (mul_eq_zero.mp x).resolve_left (by positivity)
    have b := (mul_eq_zero.mp y).resolve_left (by positivity)
    simpa [Scheme.cost,Scheme.x,Scheme.y,disk,t,a,b] using e
  intro v
  exact (scalar h k).unique (capped h v)

end ClockNetwork.Tolerance
