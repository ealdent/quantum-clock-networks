import Formal.ClockLampFrameFactor

/-!
A finite distribution of unit phases on a spectrum. A complete
one has identity second moment. Only a later step must realize
the phases, up to a common factor, by actual clock readings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

structure Pattern (A I : Type) [Fintype A] extends Draw A where
  z : A → I → ℂ
  unit : ∀ k i, Complex.normSq (z k i) = 1

def delta (u v : I → ℂ) (i j : I) := u i*conj (u j) - v i*conj (v j)

def contrast (u v z : I → ℂ) := Complex.normSq (pulse u z) - Complex.normSq (pulse v z)

namespace Pattern
variable (p : Pattern A I)

def corr (i j : I) := p.toDraw.avg (fun k => p.z k i * conj (p.z k j))

def Complete := ∀ i j, i ≠ j → p.corr i j = 0

omit [Fintype I] in
theorem diag (i : I) : p.corr i i = 1 := by
  simp only [corr,Complex.mul_conj,p.unit,Complex.ofReal_one,Draw.const]

omit [Fintype I] in
theorem flip (i j : I) : p.corr j i = conj (p.corr i j) := by
  simp only [corr,← Draw.star,map_mul,starRingEnd_self_apply,mul_comm]

omit [Fintype I] in
theorem moment (h : p.Complete) (i j : I) : p.corr i j = if i=j then 1 else 0 := by
  split
  · subst j
    exact p.diag _
  exact h _ _ ‹_›

def gain (u v : I → ℂ) := p.toDraw.real (fun i => |contrast u v (p.z i)|)/2

theorem evaluate (u v : I → ℂ) :
    LampLimit.inner p.prob (fun i => pulse u (p.z i)) (fun i => pulse v (p.z i)) =
      ∑ i, ∑ j, (u i * conj (v j)) * p.corr i j := by
  have e (k : A) : (p.prob k:ℂ) * (pulse u (p.z k) * conj (pulse v (p.z k))) =
      ∑ i, ∑ j, (u i * conj (v j)) * ((p.prob k:ℂ) *
        (p.z k i * conj (p.z k j))) := by
    simp only [pulse,map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [LampLimit.inner,e]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [← mul_sum,corr,Draw.avg]

end Pattern

end ClockNetwork.LampFrame
