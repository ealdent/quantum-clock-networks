import Formal.ClockResidentPassage
import Formal.ClockResidentLearning

/-! Count actual answers. Each contact changes the count by at most
one. The two complete arms have equal length and opposite orientations
under the clockwise convention. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround Finset
variable {n : ℕ}

def depth (a : Mask n) := ∑ i, if a i then 1 else 0

theorem finite_space (a : Mask n) : depth a ≤ n := by
  have h (i : Fin n) : (if a i then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  simpa [depth] using sum_le_sum (s := univ) (fun i _ => h i)

theorem plus_one {a : Mask n} {i : Fin n} (h : a i = false) :
    depth (StillGround.flip i a) = depth a + 1 := by
  have f (j : Fin n) : (if StillGround.flip i a j then 1 else 0 : ℕ) =
      (if a j then 1 else 0) + if j = i then 1 else 0 := by
    by_cases e : j = i <;> simp [StillGround.flip,e,h]
  simp [depth,f,sum_add_distrib]

theorem minus_one {a : Mask n} {i : Fin n} (h : a i = true) :
    depth a = depth (StillGround.flip i a) + 1 := by
  have f : StillGround.flip i a i = false := by simp [StillGround.flip,h]
  simpa only [flip_flip] using plus_one f

theorem rank_contact (a : Mask n) (i : Fin n) :
    (More a i ↔ depth (link i a) = depth a + 1) ∧
    (Less a i ↔ depth a = depth (link i a) + 1) := by
  rw [(compare a i).1,(compare a i).2]
  cases e : gate a i
  · simp [link,e]
  · cases t : a i
    · simp [link,e,plus_one t]
      omega
    · simp [link,e,minus_one t]
      omega

theorem unit (a : Mask n) (i : Fin n) :
    depth a ≤ depth (link i a) + 1 ∧ depth (link i a) ≤ depth a + 1 := by
  cases e : gate a i
  · simp [link,e]
  · cases t : a i
    · have := (rank_contact _ _).1.mp ((compare _ _).2.mpr ⟨e,t⟩)
      omega
    · have := (rank_contact _ _).2.mp ((compare _ _).1.mpr ⟨e,t⟩)
      omega

theorem length_left (k : ℕ) (hk : k ≤ n) : depth (stripe true k : Mask n) = k := by
  induction k with
  | zero => simp [depth,stripe]
  | succ j ih =>
    let i : Fin n := ⟨j,by omega⟩
    have h : stripe true j i = false := by simp [stripe,i]
    have e := plus_one h
    rw [show j = i.val from rfl, flip_stripe] at e
    exact e.trans (congrArg (· + 1) (ih (by omega)))

theorem length_right (k : ℕ) (hk : k ≤ n) : depth (stripe false k : Mask n) = n-k := by
  have h (i : Fin n) : (if stripe true k i then 1 else 0 : ℕ) +
      (if stripe false k i then 1 else 0) = 1 := by
    by_cases p : i.val < k <;> simp [stripe,p]
  have e : depth (stripe true k : Mask n) + depth (stripe false k : Mask n) = n := by
    simp only [depth,← sum_add_distrib,h]
    simp
  rw [length_left k hk] at e
  omega

variable [NeZero n]

omit [NeZero n] in
theorem clockwise_cost (h : 2 ≤ n) (b : Bool) (k : Fin n) :
    depth (turn (stripe b k.val : Mask n)) =
      if b then depth (stripe b k.val : Mask n) + 1 else depth (stripe b k.val : Mask n) - 1 := by
  rw [(on_fault h _ k (sole b k)).1,stride h]
  cases b
  · rw [length_right _ (by omega),length_right _ (by omega)]
    simp
    omega
  · simp [length_left _ k.isLt.le,length_left _ k.isLt]

theorem half_gain (h : 2 ≤ n) :
    Flow.gains (fun _ : Legal n => 1) (fun v => depth v.val)
      (fun v => depth (turn v.val)) = (n:ℝ) := by
  unfold Flow.gains
  rw [← Equiv.sum_comp coords (fun v => if depth v.val < depth (turn v.val) then (1:ℝ) else 0),
    Fintype.sum_prod_type]
  have E (b : Bool) (i : Fin n) :
      depth (coords (b,i)).val < depth (turn (coords (b,i)).val) ↔ b = true := by
    change depth (stripe b i.val : Mask n) < depth (turn (stripe b i.val : Mask n)) ↔ _
    rw [clockwise_cost h]
    cases b <;> simp
  simp [E]

end ClockNetwork.Resident.Ring
