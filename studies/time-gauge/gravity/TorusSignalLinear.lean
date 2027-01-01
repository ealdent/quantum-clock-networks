import TorusSignalPair

/-! # Exact two-variable weighted covariance, including both real polarizations -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open LatticeCharge (Site)
namespace Gaussian
variable (j : Site)

def linear (a b c d : ℂ) (z : Labels) : ℂ :=
  a * plus j z + b * minus j z + c * conj (plus j z) + d * conj (minus j z)

private theorem expand (a b c d A B C D : ℂ) :
    linear j a b c d * linear j A B C D =
    (a*A) • mon (pos j) (neg j) 2 0 0 0 +
    (b*B) • mon (pos j) (neg j) 0 2 0 0 +
    (c*C) • mon (pos j) (neg j) 0 0 2 0 +
    (d*D) • mon (pos j) (neg j) 0 0 0 2 +
    (a*B+b*A) • mon (pos j) (neg j) 1 1 0 0 +
    (a*C+c*A) • mon (pos j) (neg j) 1 0 1 0 +
    (a*D+d*A) • mon (pos j) (neg j) 1 0 0 1 +
    (b*C+c*B) • mon (pos j) (neg j) 0 1 1 0 +
    (b*D+d*B) • mon (pos j) (neg j) 0 1 0 1 +
    (c*D+d*C) • mon (pos j) (neg j) 0 0 1 1 := by
  funext z
  simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,linear,mon,
    pow_zero,pow_one,mul_one,one_mul,plus,minus,pos,neg]
  ring

theorem weighted_linear (a b c d A B C D : ℂ) :
    weighted j (linear j a b c d * linear j A B C D) =
      a * (C - B) + b * (D - A) + c * (A - D) + d * (B - C) := by
  rw [expand]
  simp only [map_add,map_smul,smul_eq_mul,weighted_mon]
  norm_num [val,Nat.factorial]
  ring

def pulse (i : Fin 4) (z : Labels) :=
  ![(plus j z + minus j z).re,(plus j z - minus j z).im,
    (plus j z + minus j z).im,-(plus j z - minus j z).re] i

def table : Fin 4 → Fin 4 → ℂ :=
  ![![1/2,1/2,1/2,1/2],![-Complex.I/2,Complex.I/2,Complex.I/2,-Complex.I/2],
    ![-Complex.I/2,-Complex.I/2,Complex.I/2,Complex.I/2],![-1/2,1/2,-1/2,1/2]]

theorem pulse_eq (i : Fin 4) :
    (fun z => (pulse j i z : ℂ)) =
      linear j (table i 0) (table i 1) (table i 2) (table i 3) := by
  funext z
  fin_cases i <;>
    simp [pulse,table,linear,Complex.re_eq_add_conj,Complex.im_eq_sub_conj,div_eq_mul_inv,Complex.inv_I] <;> ring

theorem pulse_good (i : Fin 4) : Good (pulse j i) := by
  fin_cases i
  · exact ((Good.re _).add (Good.re _))
  · exact ((Good.im _).sub (Good.im _))
  · exact ((Good.im _).add (Good.im _))
  exact ((Good.re _).sub (Good.re _)).neg

#print axioms weighted_linear
end Gaussian
end ADM.Quantum.AntiWick.Infinite.Signal
