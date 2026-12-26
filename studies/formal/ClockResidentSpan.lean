import Formal.ClockResidentBounds

/-! Retrospective depth without a dynamical parameter. The argument k
counts how many answers are available. We exhibit the two complete
chains in the order of accessible data and count the fraction with
space on both sides. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround Finset
variable {n : ℕ}

def arm (b : Bool) (k : ℕ) : Mask n :=
  if b then stripe true k else stripe false (n-k)

def cell (b : Bool) (i : Fin n) : Fin n :=
  if b then i else ⟨n-1-i.val,by omega⟩

theorem available (b : Bool) (k : ℕ) (j : Fin n) :
    arm b k j = true ↔ (cell b j).val < k := by
  cases b <;> simp [arm,cell,stripe]
  omega

theorem arm_rank (b : Bool) (k : ℕ) (hk : k ≤ n) :
    depth (arm b k : Mask n) = k := by
  cases b
  · simp only [arm,Bool.false_eq_true,if_false,length_right _ (Nat.sub_le n k)]
    omega
  · exact length_left _ hk

theorem includes (b : Bool) (k l : ℕ) (hk : k ≤ n) :
    Recover (arm b k : Mask n) (arm b l) ↔ k ≤ l := by
  rw [recover_iff]
  constructor
  · intro h
    by_contra! e
    have lt : l < n := by omega
    let j : Fin n := ⟨l,lt⟩
    have g : cell b (cell b j) = j := by
      cases b <;> simp [cell,Fin.ext_iff]
      omega
    have d := h (cell b j) ((available _ _ _).mpr (by rw [g]; exact e))
    rw [available,g] at d
    exact Nat.lt_irrefl _ d
  · intro h i p
    rw [available] at p ⊢
    omega

theorem adjacent (h : 2 ≤ n) (b : Bool) (i : Fin n) :
    link (cell b i) (arm b i.val) = arm b (i.val+1) ∧
    More (arm b i.val) (cell b i) := by
  have dark : arm b i.val (cell b i) = false := by
    cases b <;> simp [cell,arm,stripe]
    omega
  have direct : link (cell b i) (arm b i.val) = arm b (i.val+1) := by
    cases b
    · let j := cell false i
      have e : j.val = n-(i.val+1) := by simp [j,cell]; omega
      have f : j.val+1 = n-i.val := by omega
      have t := stride h false j
      rw [f,e] at t
      exact (congrArg (link j) t).symm.trans (reverse h j _)
    · exact stride h _ _
  refine ⟨direct,(compare _ _).2.mpr ⟨?_,dark⟩⟩
  by_contra he
  have e : (arm b i.val : Mask n) = arm b (i.val+1) := by simpa [link,he] using direct
  have d := congrArg depth e
  rw [arm_rank _ _ i.isLt.le,arm_rank _ _ i.isLt] at d
  omega

theorem long_recall (h : 2 ≤ n) (b : Bool) (i : Fin n) (w : World (Fin n)) :
    let a : Mask n := arm b i.val
    let next : Mask n := arm b (i.val+1)
    let j := cell b i
    Cover a next ∧
    (∀ k, k ≤ i.val →
      restrictTo (arm b k) (see next w) = see (arm b k) w ∧
      see (arm b k) (twin j w) = see (arm b k) w) ∧
    see next (twin j w) ≠ see next w := by
  intro a next j
  obtain ⟨ea,hi⟩ := adjacent h b i
  have g := entire_past hi w
  rw [ea] at g
  refine ⟨by rw [← show link j a = next from ea]; exact no_between hi,?_,g.2⟩
  intro k hk
  exact ⟨restore ((recover_iff _ _).mp ((includes _ _ _ (hk.trans i.isLt.le)).mpr (by omega))) _,
    g.1 _ ((includes _ _ _ (hk.trans i.isLt.le)).mpr hk)⟩

variable [NeZero n]

theorem own_arm (a : Mask n) (ha : Good a) : ∃ b, a = arm b (depth a) := by
  obtain ⟨i,hi⟩ := card_eq_one.mp ha
  obtain ⟨b,rfl⟩ := shape hi
  refine ⟨b,?_⟩
  cases b
  · rw [length_right _ i.isLt.le]
    simp [arm,show n-(n-i.val) = i.val by omega]
  · rw [length_left _ i.isLt.le]; rfl

theorem room (d : ℕ) (pos : 0 < d) (hd : 2*d ≤ n) :
    (∑ v : Legal n, if d ≤ depth v.val ∧ depth v.val + d ≤ n then 1 else 0 : ℕ) =
      2 * (n - 2*d + 1) := by
  let f (v : Legal n) := if d ≤ depth v.val ∧ depth v.val + d ≤ n then 1 else 0
  have E (b : Bool) (i : Fin n) :
      f (coords (b,i)) = if d ≤ i.val ∧ i.val ≤ n-d then 1 else 0 := by
    change (if d ≤ depth (stripe b i.val : Mask n) ∧ depth (stripe b i.val : Mask n) + d ≤ n
      then 1 else 0) = _
    cases b
    · rw [length_right _ i.isLt.le]
      split_ifs <;> omega
    · rw [length_left _ i.isLt.le]
      split_ifs <;> omega
  have c : (∑ i : Fin n, if d ≤ i.val ∧ i.val ≤ n-d then 1 else 0 : ℕ) = n-2*d+1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if d ≤ i ∧ i ≤ n-d then 1 else 0) n,← sum_filter]
    have t : (range n).filter (fun k => d ≤ k ∧ k ≤ n-d) = Icc d (n-d) := by
      ext k
      simp only [mem_filter,mem_Icc,mem_range]
      omega
    rw [t,sum_const,smul_eq_mul,mul_one,Nat.card_Icc]
    omega
  change ∑ v, f v = _
  rw [← Equiv.sum_comp coords f,Fintype.sum_prod_type,Fintype.sum_bool]
  simp_rw [E,c,two_mul]

end ClockNetwork.Resident.Ring
