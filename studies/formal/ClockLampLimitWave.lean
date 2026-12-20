import Formal.ClockLampLimitBound

/-!
A complete phase schedule preserves the inner products of
amplitude vectors, including on degenerate physical spaces once
there is one amplitude per distinct energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open FiniteDial LampDecision Selection Reservoir
variable {A : Type} [Fintype A]
variable {I : Type} [Fintype I] {E : I → ℝ} {a : ℝ}

def pulse (u z : I → ℂ) := ∑ i, u i * z i

def dial (E : I → ℝ) (a t : ℝ) (i : I) := rotation (-(a*E i)) t

def sample (R : Rule E a A) (u : I → ℂ) (k : A) := pulse u (dial E a (R.time k))

def overlapSum (u v : I → ℂ) := ∑ i, u i * conj (v i)

variable (R : Rule E a A)

omit [Fintype I] in
theorem impulse (i j : I) :
    ∑ k, (R.prob k:ℂ) * (dial E a (R.time k) i * conj (dial E a (R.time k) j)) =
      if i=j then 1 else 0 := by
  have f (k : A) : dial E a (R.time k) i * conj (dial E a (R.time k) j) =
      R.vector 0 k j * conj (R.vector 0 k i) := by
    simp only [dial,Rule.vector,zero_add,flip_time,neg_neg,mul_comm]
  simp only [f,R.orthogonal,eq_comm (a:=j)]

theorem gram (u v : I → ℂ) :
    inner R.prob (sample R u) (sample R v) = overlapSum u v := by
  have e (k : A) : (R.prob k:ℂ) * (sample R u k * conj (sample R v k)) =
      ∑ i, ∑ j, (u i * conj (v j)) * ((R.prob k:ℂ) *
        (dial E a (R.time k) i * conj (dial E a (R.time k) j))) := by
    simp only [sample,pulse,map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [inner,e]
  rw [sum_comm]
  unfold overlapSum
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [← mul_sum,impulse]
  simp

theorem norm (u : I → ℂ) : energy R.prob (sample R u) = weight u := by
  have h := gram R u u
  simp only [inner,overlapSum,Complex.mul_conj,← Complex.ofReal_mul,← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective h

end ClockNetwork.LampLimit
