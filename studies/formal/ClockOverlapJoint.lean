import Formal.ClockOverlapAnyCell

/-! The whole device, with the pointers. The quadratic form used
for the error bound is the expectation of this Hermitian operator. -/
noncomputable section
namespace ClockNetwork.Overlap.Book
open Finset Resident ComplexConjugate
open Resident.Ring (Mask bad Legal)
open Resident.Ring.Panel (shift)
variable {n : ℕ}

theorem compare_self (i : Fin n) (b : Bool) (f g : State n) :
    Law.inner f (disagree i b g) = Law.inner (disagree i b f) g := by
  have l (u : State n) : disagree i false u = sense i u := by
    funext x
    simp only [disagree,sense]
    split <;> simp
  have r (u : State n) : disagree i true u =
      fun x => (if bad x.1 i then u x else 0) - sense i u x := by
    funext x
    simp only [disagree,sense]
    split <;> simp
  cases b
  · rw [l,l,self]
  · rw [r,r]
    have t := self i f g
    simp only [Law.inner,map_sub,mul_sub,sub_mul,sum_sub_distrib,
      apply_ite (starRingEnd ℂ),map_zero,mul_ite,ite_mul,mul_zero,zero_mul] at t ⊢
    rw [t]

def inner (F G : Joint n) := ∑ z, Law.inner (F z) (G z)

variable (h : 2 ≤ n) (q : Mask n) (μ : ℝ)

def drive (F : Joint n) (z : Mask n) (x : Raw n) :=
  device h q μ (F z) x + strain z * F z x + ∑ i, disagree i (z i) (F z) x

theorem pair (F G : Joint n) (z : Mask n) :
    Law.inner (F z) (drive h q μ G z) =
    Law.inner (F z) (device h q μ (G z)) + strain z * Law.inner (F z) (G z) +
    ∑ i, Law.inner (F z) (disagree i (z i) (G z)) := by
  simp only [drive,Law.inner,mul_add,mul_sum,mul_left_comm (strain z : ℂ),sum_add_distrib]
  rw [sum_comm (s := (univ : Finset (Fin n)))]

theorem reciprocal (F G : Joint n) :
    inner F (drive h q μ G) = inner (drive h q μ F) G := by
  refine sum_congr rfl fun z _ => ?_
  rw [pair,symmetric]
  simp_rw [compare_self]
  simp only [drive,Law.inner,map_add,map_mul,map_natCast,map_sum,add_mul,sum_mul,
    sum_add_distrib,mul_assoc,mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n)))]

theorem expectation (F : Joint n) :
    (inner F (drive h q μ F)).re = total h q μ F := by
  have a (i : Fin n) (b : Bool) (f : State n) :
      Law.inner f (disagree i b f) = ↑(Law.mass (disagree i b f)) := by
    rw [← Law.norm,← compare_self,sum_at]
  rw [inner,Complex.re_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [pair,Law.norm]
  simp [a,level,surcharge,probe,add_assoc]

def Stationary (F : Joint n) (E : ℝ) :=
  ∀ z x, drive h q μ F z x = E * F z x

theorem value {F : Joint n} {E : ℝ} (k : Stationary h q μ F E) :
    total h q μ F = E * weight F := by
  unfold Stationary at k
  have a (z : Mask n) : Law.inner (F z) (drive h q μ F z) = E * Law.inner (F z) (F z) := by
    simp only [Law.inner,k,mul_sum,mul_left_comm (E:ℂ)]
  simp [← expectation,inner,a,Law.norm,weight,mul_sum]

theorem zero_device (x : Raw n) : device h q μ 0 x = 0 := by
  simp [device,Law.H,Law.P,sense]

theorem zero_drive {F : Joint n} {z : Mask n} (t : F z = 0) (x : Raw n) :
    drive h q μ F z x = 0 := by
  simp [drive,t,zero_device,disagree,sense]

variable [NeZero n]

theorem embedded_eigen {u : Wave (Legal n)} {E : ℝ}
    (k : ∀ v, H shift (test q) μ u v = E * u v) (x : Raw n) :
    device h q μ (extend u) x = E * extend u x := by
  by_cases t : penalty x = 0
  · obtain ⟨v,rfl⟩ := (clean x).mp t
    rw [restriction,recovered,k]
    exact congrArg (fun c => (E:ℂ) * c) (congrFun (recovered u) v).symm
  · rw [← away h q μ _ _ t,supported,zero_device]
    simp [extend,t]

end ClockNetwork.Overlap.Book
