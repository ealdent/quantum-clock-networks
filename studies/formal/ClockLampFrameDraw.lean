import Formal.ClockLampLimitClock

/-!
Finite strictly positive probability weights. The moments here
are expectations of ordinary complex variables, with independent
draws implemented by products.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

structure Draw (A : Type) [Fintype A] where
  prob : A → ℝ
  positive : ∀ i, 0 < prob i
  total : ∑ i, prob i = 1

namespace Draw
variable (p : Draw A) (q : Draw B)

def avg (u : A → ℂ) := ∑ i, (p.prob i:ℂ) * u i
def real (u : A → ℝ) := ∑ i, p.prob i * u i

theorem ofReal (u : A → ℝ) : (p.real u : ℂ) = p.avg (fun i => (u i:ℂ)) := by
  simp [real,avg]

theorem const (x : ℂ) : p.avg (fun _ => x) = x := by
  simp only [avg,← sum_mul,← Complex.ofReal_sum,p.total,Complex.ofReal_one,one_mul]

theorem add (u v : A → ℂ) :
    p.avg (fun i => u i + v i) = p.avg u + p.avg v := by
  simp [avg,mul_add,sum_add_distrib]

theorem scale (c : ℂ) (u : A → ℂ) :
    p.avg (fun i => c * u i) = c * p.avg u := by
  simp only [avg,mul_sum,mul_left_comm _ c]

theorem star (u : A → ℂ) :
    p.avg (fun i => conj (u i)) = conj (p.avg u) := by
  simp [avg]

def prod : Draw (A × B) where
  prob i := p.prob i.1 * q.prob i.2
  positive i := mul_pos (p.positive _) (q.positive _)
  total := by simp [Fintype.sum_prod_type,← mul_sum,q.total,p.total]

theorem independent (u : A → ℂ) (v : B → ℂ) :
    (p.prod q).avg (fun i => u i.1 * v i.2) = p.avg u * q.avg v := by
  simp only [avg,prod,Fintype.sum_prod_type,Complex.ofReal_mul,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem first (u : A → ℂ) :
    (p.prod q).avg (fun i => u i.1) = p.avg u := by
  simpa [const] using p.independent q u (fun _ => 1)

theorem project (u : A → ℝ) :
    (p.prod q).real (fun i => u i.1) = p.real u := by
  apply Complex.ofReal_injective
  rw [ofReal,ofReal]
  exact p.first q (fun i => (u i:ℂ))

end Draw

end ClockNetwork.LampFrame
