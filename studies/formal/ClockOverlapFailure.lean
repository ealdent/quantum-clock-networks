import Formal.ClockOverlapMode

/-! An exact failure of the two-flag estimator under stationarity.
The reverse alignment is certain but the test estimates one half.
No violation of the hard comparisons is responsible. -/
noncomputable section
namespace ClockNetwork.Overlap.Network.Six
open Finset Classical Resident
open Pair (Row)
open Resident.Ring (Legal Mask coords turn ahead back)
open Resident.Ring.Panel (shift)
open RingPair (instrument Admitted neighbour)

local notation "G" => RingPair.oriented (n := 6) false

theorem reverse_only (i : Legal 6) : flags G i (shift i) = 0 := by
  unfold flags
  apply sum_eq_zero
  rintro ⟨x,y⟩ _
  split
  · rename_i e
    have u : ¬(Admitted (x,y) ∧ RingPair.side (x,y) = false) := by
      rintro ⟨a,t⟩
      have z : y = Wire.lift turn x := by
        rcases ((RingPair.possibilities (by decide) x y).mp a).2 with v|v
        · exact v
        · have w : (shift i).val = (shift.symm i).val :=
            e.2.symm.trans ((congrArg Wire.Word.flags v).trans (congrArg turn.symm e.1))
          exact (separate (by decide) i (Subtype.ext w)).elim
      simp [RingPair.side,z] at t
    simp [RingPair.oriented,u]
  · rfl

theorem positive : 0 < Law.mass G := by
  let x : Wire.Word 6 := ⟨fun _ => false,false,fun _ => false,fun _ => false,fun _ => false⟩
  have nz : G ≠ 0 := by
    intro e
    have t := RingPair.definite x
    rw [e] at t
    exact zero_ne_one t
  exact lt_of_le_of_ne (Law.positive_mass _) (Ne.symm (mt (Law.zero_mass _).mp nz))

theorem unchanged (g : Row 6 → ℂ) (t : (instrument 6).energy g = 0) :
    prob 1 (flags (mode g)) = prob 1 (flags g) := by
  have s := (ground (by decide) t).1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rename_i u
    rw [row_weight]
    by_cases p : j = shift i ∨ j = shift.symm i
    · rcases p with rfl|rfl
      · exact (u rfl).elim
      · have z := (detects (by decide) i _).mp u
        have e : pattern (Book.site i) = -1 := by
          rcases z with z|z <;> rw [z] <;> simp [pattern,ahead]
        rw [e]
        simp
    rw [s _ _ (not_or.mp p).1 (not_or.mp p).2,mul_zero]
  · rfl

theorem weights :
    ∑ i : Legal 6, Complex.normSq (pattern (Book.site i)) = 24 := by
  rw [← Equiv.sum_comp coords (fun i => Complex.normSq (pattern (Book.site i))),
    Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Book.site,Equiv.symm_apply_apply]
  norm_num [Fin.sum_univ_succ,pattern,Complex.normSq_apply]

theorem counterexample :
    ∃ f : Row 6 → ℂ, Supported f ∧ (instrument 6).H f = (3/2 : ℂ) • f ∧
      0 < Law.mass f ∧ (∑ i, flags f i (shift.symm i)) = Law.mass f ∧
      6 * prob 1 (flags f) = Law.mass f := by
  have h : 2 ≤ 6 := by decide
  have z : (instrument 6).energy G = 0 := RingPair.achieved h _
  have s := ground h z
  have k : Supported G := ((RingPair.all_ground h _).mp z).1
  have t : Supported (mode G) := fun r a => by rw [mode,k _ a,mul_zero]
  let a : Legal 6 := coords (true,0)
  let c := flags G a (shift.symm a)
  have m : Law.mass G = 12 * c := by
    rw [← total h k,row_total h s a,split_row (separate h) s.1,reverse_only]
    norm_num [c]
  have v (i : Legal 6) : row (flags (mode G)) i = flags (mode G) i (shift.symm i) := by
    have d : OnCycle shift (flags (mode G)) := by
      intro x y u w
      rw [row_weight,s.1 x y u w,mul_zero]
    rw [split_row (separate h) d,row_weight G i (shift i),reverse_only,mul_zero,zero_add]
  have b : (∑ i, flags (mode G) i (shift.symm i)) = Law.mass (mode G) := by
    rw [← total h t]
    exact sum_congr rfl fun i _ => (v i).symm
  have w : Law.mass (mode G) = 24 * c := by
    rw [← b,← weights,sum_mul]
    exact sum_congr rfl fun i _ => by rw [row_weight,(constant h s i a).2]
  refine ⟨_,t,standing z,by linarith [positive],b,?_⟩
  rw [unchanged G z,diagnose h s _ a,w]
  unfold c
  ring

end ClockNetwork.Overlap.Network.Six
