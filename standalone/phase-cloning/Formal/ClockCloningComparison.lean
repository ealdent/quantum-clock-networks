import Formal.ClockCloningOptimum

/-!
The stationary three-clock problem and asymmetric probabilistic phase cloning have the same optimal joint score at every threshold. Only the cloner postselects.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]
open MeasureTheory
open scoped RingHaar

namespace Operational

theorem plateau {b : ℝ} (k : b ≤ accuracy d 0) :
    Best d b (Witness.factor d 0) (Cloning.success d 0) := by
  have h := le_refl (0:ℝ)
  obtain ⟨⟨F,g,m,v,u,e,r⟩,_⟩ := best d h
  rw [optimal_score h,zero_mul,add_zero,mul_one] at u
  refine ⟨⟨F,g,m,k.trans v,u,e,r⟩,?_⟩
  intro J inst A f w _
  have t := pos A w
  rw [joint_eq,acceptance_eq]
  have c := Ensemble.line_bound (pieces A) (b:=0) h t (by simp)
  simp only [zero_mul,add_zero,mul_one] at c
  exact ⟨c,Ensemble.level_cost _ (fit A f) t⟩

theorem no_threshold_six : Best 6 0 (3/4) (9/11) := by
  have b := plateau (show (0:ℝ) ≤ accuracy 6 0 from by rw [six_agreement];norm_num)
  rw [even_ticks (by decide : Even 6),six_unrestricted] at b
  exact b

variable {X : Type} [Fintype X] {G : Operator X} {δ : ℝ} (P : Pair G δ)
variable (s : SymmetricOp G) (p : δ ≠ 0)
include s p

theorem common (d : ℕ) [NeZero d] {b : ℝ} (h : b ≤ 1) :
    ∃ t y, Witness.Best P d b t ∧ Best d b t y := by
  rcases h.eq_or_lt with rfl|l
  · exact ⟨_,_,Witness.exact_end P s p,endpoint d⟩
  rcases le_total b (accuracy d 0) with k|k
  · exact ⟨_,_,Witness.plateau P s p k,plateau k⟩
  obtain ⟨a,z,rfl⟩ := range_of_accuracy k l
  exact ⟨_,_,Witness.frontier P s p z,best d z⟩

theorem at_six : ∃ t y : ℝ, Witness.Best P 6 (99/100) t ∧ Best 6 (99/100) t y ∧
    30946712/100000000 ≤ t ∧ t ≤ 30946713/100000000 ∧
    9881923858/10000000000 ≤ y ∧ y ≤ 9881923859/10000000000 := by
  obtain ⟨a,g,r,k⟩ := Cloning.six
  have v := Witness.frontier P s p (d:=6) g
  have w := best 6 g
  rw [r] at v w
  obtain ⟨x,z,h⟩ := six_value
  obtain ⟨i,j⟩ := interval_bound P s p v near_pos x
  exact ⟨_,_,v,w,z.trans i,j.trans h,k⟩

end Operational

end ClockNetwork.Cloning
