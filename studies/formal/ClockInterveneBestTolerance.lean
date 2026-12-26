import Formal.ClockInterveneProjection

/-! The improved threshold is optimal for the aligned coincidence probabilities. The attaining source has one fewer outside level, the same detector and an energy-conserving meter channel. -/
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
theorem partial_sum (d : ℕ) (i : Fin l) :
    ∑ j : Fin d, phaseRow i j = if (d+1) ∣ i.val then (d:ℂ) else -1 := by
  let a : Fin (d+1) := ⟨i.val % (d+1),Nat.mod_lt _ (by omega)⟩
  have w : a = 0 ↔ (d+1) ∣ i.val := by
    rw [Fin.ext_iff]
    exact Nat.dvd_iff_mod_eq_zero.symm
  have u := Ladder.orthogonality a 0
  have t (j : Fin (d+1)) : Ladder.χ (0 : Fin (d+1)) j = 1 := by
    simp [Ladder.χ,Ladder.mode,Pulse.wave]
  simp only [t,map_one,mul_one] at u
  simp only [Ladder.χ,show a.val = i.val % (d+1) from rfl,
    Ladder.reduce,diagOne,w,Fin.sum_univ_succ,Fin.val_zero,pow_zero] at u
  simp only [phaseRow,Fin.val_succ]
  split <;> rename_i h <;> simp [h] at u <;> linear_combination u

theorem exact_error [NeZero d] (i : Fin l) :
    |prediction d i - proposed (d+1) (i,i) (true,true)| = tolerance (d+1) := by
  have n : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have g : 0 ≤ tolerance (d+1) := by unfold tolerance peak; positivity
  rw [formula,partial_sum,on_diagonal]
  split
  · have e : ‖(d:ℂ)‖^2 * (d:ℝ)⁻¹ * keep d * ((↑(d+1:ℕ):ℝ)⁻¹)^2 -
        1/((↑(d+1:ℕ):ℝ)*↑(d+1:ℕ)) = -tolerance (d+1) := by
      rw [Complex.norm_natCast]
      simp only [tolerance,peak,keep,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      field_simp
      ring
    rw [e,abs_neg,abs_of_nonneg g]
  have e : ‖(-1:ℂ)‖^2 * (d:ℝ)⁻¹ * keep d * ((↑(d+1:ℕ):ℝ)⁻¹)^2 =
      tolerance (d+1) := by
    simp only [tolerance,peak,keep,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,norm_neg,norm_one]
    field_simp
  rw [sub_zero,e,abs_of_nonneg g]

theorem physical [NeZero d] :
    State (outer (start d)) ∧
    Invariant (sumLaw (P+Q) (sumLaw (0 : Unit → ℝ) cost)) (outer (start d)) ∧
    Isometry (send (d := d)) ∧ Conserves (sumLaw (0 : Unit → ℝ) (cost (d := d))) F unused send ∧
    ∀ (l : ℕ) (i : Fin l),
      |prediction d i - proposed (d+1) (i,i) (true,true)| = tolerance (d+1) :=
  ⟨state,stationary,isometry d,conserved,fun _ => exact_error⟩

/-- A stationary alternative to the aligned coincidence test. The
other three answers still have to exist. They need not match here. -/
def within (m : ℕ) [NeZero m] (δ : ℝ) :=
  ∃ (X Z D : Type) (_ : Fintype X) (_ : Fintype Z) (_ : Fintype D)
    (E G : X → ℝ) (R : Z → ℝ) (r : Table (Port m × X × Z))
    (V : Send (X × Z) (Port m) D) (L : D → ℝ),
      Fintype.card Z < m ∧ State r ∧ Invariant (sumLaw (P + Q) (sumLaw (E + G) R)) r ∧
      Isometry V ∧ Conserves (sumLaw (E + G) R) F L V ∧
      ∀ i : Fin (2*m),
        |(response m).output (emit (Bridge.first P Q E G (tick m) r (i,i)) V) (true,true)
          - proposed m (i,i) (true,true)| ≤ δ

theorem sharp [NeZero d] (δ : ℝ) : within (d+1) δ ↔ tolerance (d+1) ≤ δ := by
  constructor
  · rintro ⟨X,Z,D,f,g,j,E,G,R,r,V,L,a,s,h,y,_,b⟩
    obtain ⟨σ,W,u,v,p,l⟩ := pull_event P Q E G R (tick (d+1)) s h y (response (d+1)) (true,true)
    refine robust _ _ _ u v p.yes a ?_
    intro i
    rw [l]
    exact b i
  intro h
  refine ⟨Unit,Fin d,Option (Fin d),inferInstance,inferInstance,inferInstance,
    0,0,cost,outer (start d),send,unused,by simp,state,?_,isometry d,?_,?_⟩
  · rw [add_zero]; exact stationary
  · rw [add_zero]; exact conserved
  intro i
  exact (exact_error i).trans_le h

end Approximation
end Pattern
end Decision

end ClockNetwork.Intervene.Visibility
