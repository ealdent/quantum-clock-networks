import Formal.ClockReadoutEnergy

/-!
The expectation of any effect on a superposition, with all
interference terms retained. A commuting effect has zero
response to beating between different energies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate

variable {K : Type} [Fintype K]
variable (P : Meter d X) (t : ZMod d) (v : K → X → ℂ)

theorem effect_right (u : X → ℂ) (c : K → ℂ) :
    P.effect t u (expand v c) = ∑ i, c i * P.effect t u (v i) := by
  suffices ∀ s : Finset K, P.effect t u (fun x => ∑ i ∈ s, c i*v i x) =
      ∑ i ∈ s, c i * P.effect t u (v i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using P.linear t u u u 0 0
  | @insert i s h ih =>
    have a := P.linear t u (v i) (fun x => ∑ j ∈ s, c j*v j x) (c i) 1
    rw [ih] at a
    simpa only [sum_insert h,one_mul] using a

theorem effect_left (u : X → ℂ) (c : K → ℂ) :
    P.effect t (expand v c) u = ∑ i, conj (c i) * P.effect t (v i) u := by
  rw [← P.adjoint,effect_right,map_sum]
  simp only [map_mul,P.adjoint]

theorem effect_sum (a c : K → ℂ) :
    P.effect t (expand v a) (expand v c) =
      ∑ i, ∑ j, conj (a i) * c j * P.effect t (v i) (v j) := by
  rw [effect_left]
  simp only [effect_right,mul_sum,mul_assoc]

variable {G : Operator X} (m : Invariant G P) (r : K → ℝ)
variable (e : ∀ i, Eigen G (r i) (v i))
include m e

theorem fixed_expectation (c : K → ℂ) (τ : ℝ) :
    P.effect t (run v r c τ) (run v r c τ) = P.effect t (expand v c) (expand v c) := by
  rw [run,effect_sum,effect_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : r i = r j
  · rw [h,map_mul]
    linear_combination conj (c i)*c j*P.effect t (v i) (v j)*rotation_unit (-r j) τ
  simp only [superselection P m t (e i) (e j) h,mul_zero]

theorem diagonal_effect (a c : K → ℂ) (p : Function.Injective r) :
    P.effect t (expand v a) (expand v c) =
      ∑ i, conj (a i) * c i * P.effect t (v i) (v i) := by
  rw [effect_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _)]
  intro j _ k
  rw [superselection P m t (e i) (e j) (fun h => k (p h).symm),mul_zero]

end ClockNetwork.Register
