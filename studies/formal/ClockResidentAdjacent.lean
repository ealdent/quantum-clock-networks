import Formal.ClockResidentReliable

/-! Any independent visible claim of a neighbouring mask gives a guess
at the unknown flag. Let the claimant give any mask at all. We do not
even ask for valid marks, the right lamp values or a legal bond. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Cell
open Finset StillGround
variable {n : ℕ}

def One (a b : Mask n) := ∃ j, b = StillGround.flip j a
instance oneDec (a b : Mask n) : Decidable (One a b) := by unfold One; infer_instance

theorem different (a : Mask n) : ¬ One a a := by
  rintro ⟨j,e⟩
  have v := congrFun e j
  simp [StillGround.flip] at v

theorem no_triangle (a b : Mask n) (i : Fin n) (ha : One a b) :
    ¬ One (StillGround.flip i a) b := by
  obtain ⟨k,rfl⟩ := ha
  rintro ⟨j,e⟩
  by_cases h : j = i
  · subst j
    rw [flip_flip] at e
    exact different a ⟨k,e.symm⟩
  by_cases t : k = i
  · subst k
    exact different _ ⟨j,e⟩
  have p := congrFun e i
  simp [StillGround.flip,Ne.symm h,Ne.symm t] at p

variable {R : Type} [Fintype R] (P : Pages R) (a : Mask n) (i : Fin n) (B : R → Mask n)

/-- The current report has mask a when dark and flip i a when lit.
B is a mask from a separate register. -/
def adjacentWeight :=
  (∑ r, ((if One a (B r) then Complex.normSq (P.dark r) else 0) +
    if One (StillGround.flip i a) (B r)
    then Complex.normSq (P.off r) + Complex.normSq (P.lit r) else 0))/4

def inferFlag (r : R) := !decide (One a (B r))

theorem reduction : adjacentWeight P a i B ≤ guess P (inferFlag a B) := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun r _ => ?_) (by norm_num)
  by_cases h : One a (B r)
  · simp [inferFlag,h,rightAt,no_triangle a _ i h]
  · have v := add_nonneg (Complex.normSq_nonneg (P.off r)) (Complex.normSq_nonneg (P.lit r))
    by_cases u : One (StillGround.flip i a) (B r) <;> simp [inferFlag,h,u,rightAt,v]

/-- Reading the other member of this same pair on the basis of a
flag guess achieves exactly that guess rate. No information about the
other marks is asserted. -/
theorem opposite (g : R → Bool) :
    adjacentWeight P a i (fun r => if g r then a else StillGround.flip i a) = guess P g := by
  have d : One a (StillGround.flip i a) := ⟨i,rfl⟩
  have e : One (StillGround.flip i a) a := ⟨i,by simp⟩
  unfold adjacentWeight guess
  congr 1
  refine sum_congr rfl fun r _ => ?_
  cases h : g r <;> simp [d,e,different,rightAt,h]

theorem no_duplicate (h : balanced P) (z : reject P = 0) :
    adjacentWeight P a i B ≤ 3/4 :=
  (reduction P a i B).trans (quarters P h z _).2

theorem confirmed (h : balanced P) (z : reject P = 0) (p : R → Bool)
    (hp : accuracy P p = 1) : adjacentWeight P a i B ≤ 1/2 :=
  (reduction P a i B).trans_eq (true_lamp P h z p _ hp)

theorem noisy (h : balanced P) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1)
    (hz : 6 * reject P ≤ x^2) : adjacentWeight P a i B ≤ 1-(1-x)^2/4 :=
  (reduction P a i B).trans (robust P h _ hx hy hz)

theorem forced (h : balanced P) (ha : adjacentWeight P a i B = 1) :
    1/6 ≤ reject P ∧ ∀ p : R → Bool, accuracy P p = 1 → reject P = 1/3 := by
  let g := inferFlag a B
  have c : 0 ≤ ∑ r, wrongAt P g r := by
    apply sum_nonneg
    intro r _
    unfold wrongAt rightAt
    split
    · exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    · exact Complex.normSq_nonneg _
  rw [all_errors P h] at c
  have t : 1 ≤ guess P g := ha ▸ reduction P a i B
  have k : guess P g = 1 := by linarith
  exact ⟨certain P h g k,fun p hp => third P h p g hp k⟩

end ClockNetwork.Resident.Ring.Cell
