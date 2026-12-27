import Formal.ClockResidentDepth

/-! Sharpness and the importance of endpoints. Pairs indexed by all n
growing contacts have an imbalance of exactly one unit at each internal
rank cut. A nonlocal reset or the second arm repairs the marginals in
different ways. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open Finset Flow

variable {n : ℕ}

def legalTurn : Legal n ≃ Legal n where
  toFun a := ⟨turn a.val,by rw [Good,count_turn]; exact a.property⟩
  invFun a := ⟨turn.symm a.val,by
    rw [Good,← count_turn (turn.symm a.val),Equiv.apply_symm_apply]; exact a.property⟩
  left_inv a := Subtype.ext (turn.symm_apply_apply a.val)
  right_inv a := Subtype.ext (turn.apply_symm_apply a.val)

theorem sharp_ring [NeZero n] (h : 2 ≤ n) :
    let w := fun _ : Legal n => (1:ℝ)
    let x := fun a : Legal n => depth a.val
    let y := fun a : Legal n => depth (turn a.val)
    above w x = above w y ∧
      (∀ a, x a ≤ y a + 1 ∧ y a ≤ x a + 1) ∧ 2 * gains w x y = ∑ a, w a := by
  intro w x y
  refine ⟨?_,?_,?_⟩
  · funext k
    exact (Equiv.sum_comp legalTurn (fun a => if k < x a then w a else 0)).symm
  · intro a
    obtain ⟨i,hi⟩ := card_eq_one.mp a.property
    dsimp only [x,y]
    rw [(on_fault h _ i hi).1]
    exact unit _ _
  · simp only [x,y,w,half_gain h,sum_const,card_univ,count,nsmul_eq_mul,mul_one,
      Nat.cast_mul,Nat.cast_ofNat]

/-- A fully local pair of legitimate configurations at each position
of the growing arm. Every one learns a fact. -/
theorem climbing (h : 2 ≤ n) (i : Fin n) :
    let a : Mask n := stripe true i.val
    Good a ∧ More a i ∧ depth a = i.val ∧ depth (link i a) = i.val + 1 := by
  intro a
  have ok : More a i := (compare _ _).2.mpr ⟨stripe_gate h _ _,by simp [a,stripe]⟩
  have e : depth a = i.val := length_left _ i.isLt.le
  exact ⟨(chart (true,i)).property,ok,e,((rank_contact _ _).1.mp ok).trans (by rw [e])⟩

theorem offset (k : Fin n) :
    above (fun _ : Fin n => 1) (fun i => i.val + 1) k.val -
    above (fun _ : Fin n => 1) (fun i => i.val) k.val = 1 := by
  simp only [above,← sum_sub_distrib]
  have f (i : Fin n) : (if k.val < i.val+1 then (1:ℝ) else 0) -
      (if k.val < i.val then 1 else 0) = if i = k then 1 else 0 := by
    split_ifs <;> first | ring1 | omega
  simp only [f]
  simp

theorem sharp_drift (n : ℕ) :
    let w := fun _ : Fin n => (1:ℝ)
    let x := fun i : Fin n => i.val
    let y := fun i : Fin n => i.val+1
    Close w x y 1 ∧ gains w x y = n ∧ 2 * gains w x y = (∑ t, w t) + n * 1 := by
  intro w x y
  have h : gains w x y = n := by simp [gains,w,x,y]
  refine ⟨?_,h,?_⟩
  · intro k
    by_cases e : k < n
    · have t : above w y k - above w x k = 1 := offset ⟨k,e⟩
      rw [t,abs_one]
    · have p (i : Fin n) : ¬ k < x i := by dsimp [x]; omega
      have q (i : Fin n) : ¬ k < y i := by dsimp [y]; omega
      simp [above,p,q]
  · rw [h]
    simp [w,two_mul]

/-- Add the jump n → 0. The rank distribution is now stationary,
but the price is an erasure of n answers in a single comparison. -/
theorem sharp_reset (n : ℕ) :
    let w := fun _ : Fin (n+1) => (1:ℝ)
    let x := fun i : Fin (n+1) => i.val
    let y := fun i : Fin (n+1) => (ahead i).val
    above w x = above w y ∧ gains w x y = n ∧
      ((n:ℝ)+1) * gains w x y = n * ∑ t, w t := by
  intro w x y
  have g : gains w x y = n := by
    have E (i : Fin (n+1)) : x i < y i ↔ i ≠ Fin.last n := by
      simp only [x,y,ahead,ne_eq,Fin.ext_iff,Fin.val_last]
      split <;> omega
    simp only [gains,E]
    rw [← sum_filter]
    have f : univ.filter (fun i => i ≠ Fin.last n) = univ.erase (Fin.last n) := by ext; simp
    rw [f,sum_const,card_erase_of_mem (mem_univ _)]
    simp
  refine ⟨?_,g,?_⟩
  · funext k
    exact (Equiv.sum_comp rotation.symm (fun i => if k < x i then w i else 0)).symm
  · rw [g]
    simp [w,mul_comm]

end ClockNetwork.Resident.Ring
