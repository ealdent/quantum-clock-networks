import Formal.ClockInterveneCenter

/-! A stationary pair with one fewer outside level. Only the d upper levels are used. The meter source sometimes sends the lowest state instead of matching the clock. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Pattern
namespace Approximation
open scoped Classical
open Bridge Harmonics
variable {d l : ℕ}
abbrev Clocks (d : ℕ) := Port (d+1)
abbrev Store (d : ℕ) := Unit × Fin d
def high (j : Fin d) : Clocks d := twin j.succ
def low (d : ℕ) : Clocks d := twin 0
def cost (j : Fin d) : ℝ := -(P (high j) + Q (high j))
def unused (r : Option (Fin d)) := r.elim (0:ℝ) cost

def keep (d : ℕ) : ℝ := d/(1+(d:ℝ)^2)
def send (i : Store d) (b : Clocks d) (r : Option (Fin d)) : ℂ :=
  match r with
  | none => if b = high i.2 then (Real.sqrt (keep d) : ℂ) else 0
  | some j => if j = i.2 ∧ b = low d then (Real.sqrt (1-keep d) : ℂ) else 0

theorem interval (d : ℕ) : 0 ≤ keep d ∧ keep d ≤ 1 := by
  unfold keep
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg ((d:ℝ)-1)])⟩

theorem conserved : Conserves (sumLaw (0 : Unit → ℝ) (cost (d := d))) F unused send := by
  intro x b r h
  rcases r with _|j
  · have e : b = high x.2 := by by_contra k; simp [send,k] at h
    simp [e,F,cost,sumLaw,unused]
  obtain ⟨e,f⟩ : j = x.2 ∧ b = low d := by by_contra k; simp [send,k] at h
  simp [e,f,F,low,sumLaw,unused,twin,P,Q]

theorem isometry (d : ℕ) : Isometry (send (d := d)) := by
  rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩
  rw [sum_comm,Fintype.sum_option]
  by_cases h : i = j
  · subst j
    have a := (interval d).1
    have b := sub_nonneg.mpr (interval d).2
    simp [send,diagOne,ite_and,ite_mul,← ofReal_mul,Real.mul_self_sqrt a,Real.mul_self_sqrt b]
  have z : high i ≠ high j := fun e => h (Fin.succ_injective _ (congrArg Prod.fst e))
  simp [send,diagOne,ite_and,ite_mul,h,z]

def start (d : ℕ) (x : Clocks d × Store d) :=
  if x.1 = high x.2.2 then amp (Fin d) else 0

theorem state [NeZero d] : State (outer (start d)) := by
  apply outer_state
  rw [Fintype.sum_prod_type,sum_comm]
  simp [start,ite_mul,norm_amp,NeZero.ne]

theorem stationary : Invariant (sumLaw (P+Q) (sumLaw (0 : Unit → ℝ) cost))
    (outer (start d)) := by
  intro x y h
  by_cases e : x.1 = high x.2.2
  · by_cases f : y.1 = high y.2.2
    · exact (h (by simp [sumLaw,cost,e,f]; ring)).elim
    simp [start,outer,f]
  simp [start,outer,e]
end Approximation
end Pattern
end Decision

end ClockNetwork.Intervene.Visibility
