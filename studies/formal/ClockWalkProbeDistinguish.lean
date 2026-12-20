import Formal.ClockWalkProbeCancel
import Formal.ClockLateSignOdds

/-!
Distinct reduced strings produce distinct pure states, even if phases are discarded. Testing one candidate ray against the other supplies a quantitative separation, not perfect one-shot identification.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkProbe
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open scoped Matrix ComplexConjugate
variable {x y : ℂ} {a b : ZMod 5} {i j : Fin 4} {l : List (Fin 4)}
variable {E : Type} {M : E → Mat Bit} {u v : List E} {n : ℕ}

theorem complementary (p : Probe M n) (u : List E) :
    1 - Complex.normSq (dot home (act M u home)) = Complex.normSq (act M u home 1) := by
  have a := normalized p.unitary u
  rw [dot_self,Complex.ofReal_eq_one,ClockNetwork.weight,Fin.sum_univ_two] at a
  have b : ∀ z : Qubit, dot home z = z 0 := by
    intro z
    simp [home,dot,Fin.sum_univ_two]
  rw [b]
  linarith

theorem separation (p : Probe M n) (a : Reduced u) (b : Reduced v) (d : u ≠ v) :
    1/(5:ℝ)^(n*(u.length+v.length)) ≤
      1 - Complex.normSq (dot (act M u home) (act M v home)) := by
  obtain ⟨l,h,g,t,w⟩ := difference p a b d
  rw [w,complementary p]
  exact (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) (Nat.mul_le_mul_left n t))).trans (click p.test h g)

theorem unit_overlap (x y : Qubit) (e : dot x x = 1) (h : ray x = ray y) :
    Complex.normSq (dot x y) = 1 := by
  have r : (ray x * ray y).trace = (ray x * ray x).trace := by rw [h]
  rw [LateSign.swap_trace,LateSign.swap_trace,e,one_mul] at r
  have z : dot y x = conj (dot x y) := by
    simp only [dot,map_sum,map_mul,starRingEnd_self_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [z,Complex.mul_conj,Complex.ofReal_eq_one] at r
  exact r

theorem rays (p : Probe M n) (a : Reduced u) (b : Reduced v) :
    ray (act M u home) = ray (act M v home) ↔ u = v := by
  refine ⟨fun h => ?_,fun w => by rw [w]⟩
  by_contra g
  have c := separation p a b g
  rw [unit_overlap _ _ (normalized p.unitary _) h,sub_self] at c
  exact (by positivity : (0:ℝ) < 1/5^(n*(u.length+v.length))).not_ge c

end ClockNetwork.WalkProbe
