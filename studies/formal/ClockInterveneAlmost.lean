import Formal.ClockInterveneCenter

/-! A stationary clock pair supported on d chosen labels, with matching or spare meters. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Pattern
namespace Approximation
open scoped Classical
open Bridge Harmonics
variable {m d l : ℕ}
abbrev Store (d : ℕ) := Unit × Fin d

/-- Choose d different clock labels. When matching fails both meters
get a spare label. A separate environment records the energy balance. -/
structure Design (m d : ℕ) where
  place : Fin d ↪ Fin m
  spare : Fin m
  separate : ∀ j, place j ≠ spare
  keep : ℝ
  interval : 0 ≤ keep ∧ keep ≤ 1

variable (g : Design m d)
def high (j : Fin d) := twin (g.place j)
def low := twin g.spare
def cost (j : Fin d) : ℝ := -(P (high g j) + Q (high g j))
def unused (r : Option (Fin d)) := r.elim (0:ℝ) (fun j => cost g j - F (low g))

def send (i : Store d) (b : Port m) (r : Option (Fin d)) : ℂ :=
  match r with
  | none => if b = high g i.2 then (Real.sqrt g.keep : ℂ) else 0
  | some j => if j = i.2 ∧ b = low g then (Real.sqrt (1-g.keep) : ℂ) else 0

theorem conserved : Conserves (sumLaw (0 : Unit → ℝ) (cost g)) F (unused g) (send g) := by
  intro x b r h
  rcases r with _|j
  · have e : b = high g x.2 := by by_contra k; simp [send,k] at h
    simp [e,F,cost,sumLaw,unused]
  obtain ⟨e,f⟩ : j = x.2 ∧ b = low g := by by_contra k; simp [send,k] at h
  simp [e,f,sumLaw,unused]

theorem isometry : Isometry (send g) := by
  rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩
  rw [sum_comm,Fintype.sum_option]
  by_cases h : i = j
  · subst j
    have a := g.interval.1
    have b := sub_nonneg.mpr g.interval.2
    simp [send,diagOne,ite_and,ite_mul,← ofReal_mul,Real.mul_self_sqrt a,Real.mul_self_sqrt b]
  have z : high g i ≠ high g j := fun e => h (g.place.injective (congrArg Prod.fst e))
  simp [send,diagOne,ite_and,ite_mul,h,z]

def start (x : Port m × Store d) :=
  if x.1 = high g x.2.2 then amp (Fin d) else 0

theorem state [NeZero d] : State (outer (start g)) := by
  apply outer_state
  rw [Fintype.sum_prod_type,sum_comm]
  simp [start,ite_mul,norm_amp,NeZero.ne]

theorem stationary : Invariant (sumLaw (P+Q) (sumLaw (0 : Unit → ℝ) (cost g)))
    (outer (start g)) := by
  intro x y h
  by_cases e : x.1 = high g x.2.2
  · by_cases f : y.1 = high g y.2.2
    · exact (h (by simp [sumLaw,cost,e,f]; ring)).elim
    simp [start,outer,f]
  simp [start,outer,e]
end Approximation
end Pattern
end Decision

end ClockNetwork.Intervene.Visibility
