import Formal.ClockOverlapBridge

/-! Full operator on two physical bits per site, including words with
extra defects and occupied idle spins. No constraint is imposed on the
input state. The positive sign cost acts only where a bond fails. -/
noncomputable section
namespace ClockNetwork.Overlap.Book
open Finset Resident ComplexConjugate
open Resident.Ring (Mask bad)
variable {n : ℕ}

abbrev State (n : ℕ) := Raw n → ℂ
def sense (i : Fin n) (f : State n) (x : Raw n) :=
  if bad x.1 i then (f x + f (invert i x)) / 2 else 0

theorem again (i : Fin n) (f : State n) : sense i (sense i f) = sense i f := by
  funext x
  have t : bad (invert i x).1 i = bad x.1 i := rfl
  simp only [sense,t,back_spin i x]
  split <;> ring

theorem self (i : Fin n) (f g : State n) :
    Law.inner f (sense i g) = Law.inner (sense i f) g := by
  let e : Raw n ≃ Raw n := ⟨_,_,back_spin i,back_spin i⟩
  have a : (∑ x, if bad x.1 i then conj (f x) * g (invert i x) else 0) =
      ∑ x, if bad x.1 i then conj (f (invert i x)) * g x else 0 := by
    rw [← Equiv.sum_comp e (fun x => if bad x.1 i then conj (f x) * g (invert i x) else 0)]
    refine sum_congr rfl fun x _ => ?_
    change (if bad x.1 i then conj (f (invert i x)) * g (invert i (invert i x)) else 0) = _
    rw [back_spin]
  have distribute (b : Bool) (x y : ℂ) :
      (if b then (x+y)/2 else 0) =
        ((if b then x else 0) + (if b then y else 0)) / 2 := by cases b <;> simp
  simp only [Law.inner,sense,apply_ite (starRingEnd ℂ),map_div₀,map_add,map_ofNat,map_zero,
    mul_ite,ite_mul,mul_zero,zero_mul,mul_div_assoc',div_mul_eq_mul_div,mul_add,add_mul,
    distribute]
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,a]

def base (h : 2 ≤ n) (q : Mask n) : Law (Raw n) (Fin n) :=
  ⟨penalty,bond q,back_bond h q⟩

variable (h : 2 ≤ n) (q : Mask n) (μ : ℝ)
def device (f : State n) (x : Raw n) :=
  2 * (base h q).H f x + μ * ∑ i, sense i f x

theorem expand (f g : State n) :
    Law.inner f (device h q μ g) = 2 * Law.inner f ((base h q).H g) +
      μ * ∑ i, Law.inner f (sense i g) := by
  simp only [device,Law.inner,mul_add,mul_sum,mul_left_comm (μ:ℂ),mul_left_comm (2:ℂ),
    sum_add_distrib]
  rw [sum_comm (s := (univ : Finset (Fin n)))]

theorem symmetric (f g : State n) :
    Law.inner f (device h q μ g) = Law.inner (device h q μ f) g := by
  rw [expand,Law.hermitian]
  simp_rw [self]
  simp only [device,Law.inner,map_add,map_mul,map_ofNat,Complex.conj_ofReal,map_sum,
    add_mul,sum_mul,sum_add_distrib,mul_assoc,mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n)))]

def level (f : State n) := (Law.inner f (device h q μ f)).re

theorem form (f : State n) :
    level h q μ f = 2 * (base h q).energy f + μ * ∑ i, Law.mass (sense i f) := by
  have t (i : Fin n) : Law.inner f (sense i f) = ↑(Law.mass (sense i f)) := by
    rw [← Law.norm,← self,again]
  simp [level,expand,t,Law.energy]

end ClockNetwork.Overlap.Book
