import Formal.ClockOverlapCoupling

/-! Even the conditional probability of acquisition has no nontrivial
bound from these data. Work with unnormalised weights throughout. -/
noncomputable section
namespace ClockNetwork.Overlap.Wire
open Resident Finset Classical
open Resident.Ring (Mask)
variable {n : ℕ} {i j : Fin n} {x : Word n} {f : Word n → ℂ}

def acquired (K : Pairing n) (x : Word n) (i : Fin n) :=
  ∑ y, if Gain y.flags x.flags x.data i then K x y else 0

theorem bounds {K : Pairing n} (k : Possible f K) (x : Word n) (i : Fin n) :
    0 ≤ acquired K x i ∧ acquired K x i ≤ weight f x := by
  constructor
  · exact sum_nonneg (fun y _ => by split; exact k.nonneg _ _; exact le_rfl)
  · rw [← k.first x]
    exact sum_le_sum fun _ _ => by split; exact le_rfl; exact k.nonneg _ _

theorem full_range {e : Mask n ≃ Mask n} (a : Learned e x i) (b : ¬ Learned e.symm x i)
    (f : Word n → ℂ) (p : ℝ) :
    acquired (pairs f e p) x i = p * weight f x := by
  have left : Gain (lift e x).flags x.flags x.data i := a
  have right : ¬ Gain ((lift e).symm x).flags x.flags x.data i := b
  have ne : (lift e).symm x ≠ lift e x := fun t => right (t.symm ▸ left)
  rw [acquired,sum_eq_single (lift e x)]
  · rw [if_pos left,pairs,if_pos rfl,if_neg ne,add_zero]
  · intro y _ u
    by_cases v : (lift e).symm x = y
    · subst y; rw [if_neg right]
    · simp [pairs,Ne.symm u,v]
  · simp

theorem continuum (l : x.flags i = true) (d : x.flags j = false)
    (state : (device n).Fit f) (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) :
    Possible f (pairs f (quarter i j) p) ∧
    unordered (pairs f (quarter i j) p) = unordered (pairs f (quarter i j) 0) ∧
    acquired (pairs f (quarter i j) p) x i = p * weight f x := by
  have ne : i ≠ j := by rintro rfl; simp [l] at d
  obtain ⟨r,t⟩ := ((sides i j ne x.flags).resolve_right
    (fun k => by simpa [l,d] using k.2)).1
  have k := opposite l d r t
  exact ⟨possible state (neighbours ne).1 (neighbours ne).2 lo hi,
    same_pairs state _ _ _,full_range k.1 k.2.1 _ _⟩

/-- Every row can occur. The conclusion does not rely on null events. -/
theorem populated (x : Word n) : (device n).Fit (fun _ => 1) ∧ weight (fun _ => 1) x = 1 :=
  ⟨(fits _).mpr ⟨fun _ _ => 1,fun _ => rfl⟩,by simp [weight]⟩

/-- A guess may use all one-row evidence, every invariant, and the
whole unordered table. The mean success at the two extremes is 1/2. -/
theorem odds (l : x.flags i = true) (d : x.flags j = false)
    (state : (device n).Fit f) (guess : Pairing n → ℝ) :
    let K := fun p => pairs f (quarter i j) p
    acquired (K 1) x i = weight f x ∧ acquired (K 0) x i = 0 ∧
    (guess (unordered (K 1)) + (1 - guess (unordered (K 0))))/2 = 1/2 := by
  obtain ⟨_,e,a⟩ := continuum l d state 1 zero_le_one le_rfl
  obtain ⟨_,_,b⟩ := continuum l d state 0 le_rfl zero_le_one
  dsimp only
  rw [a,b,e,one_mul,zero_mul]
  exact ⟨rfl,rfl,by ring⟩

end ClockNetwork.Overlap.Wire
