import ClockFlow.CostSolution

/-! The joint basis and individual registers emerge from all the
single-gap solutions at once. The label j names a cost, not a date. -/
noncomputable section
namespace ClockFlow.Rungs

theorem low_bit (k j : ℕ) : low (2^k) j ↔ j.testBit k = false := by
  have p : (0:ℕ)<2^k := by positivity
  have b : j%(2*2^k)<2^k ↔ j%(2*2^k)/2^k < 1 := by
    rw [Nat.div_lt_iff_lt_mul p,one_mul]
  rw [low,b,Nat.mod_mul_left_div_self,Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not]
  omega

theorem xor_last (j : ℕ) :
    j ^^^ 1 = if j%2=1 then j-1 else j+1 := by
  have h : (j ^^^ 1)/2=j/2 := by rw [Nat.xor_div_two]; simp
  have q := Nat.xor_mod_two_eq_one (a := j) (b := 1)
  split_ifs <;> omega

theorem partner_bits (k j : ℕ) : partner (2^k) j = j ^^^ 2^k := by
  have p : (0:ℕ)<2^k := by positivity
  have h := Nat.mod_add_div (j ^^^ 2^k) (2^k)
  rw [Nat.xor_mod_two_pow,Nat.mod_self,Nat.xor_zero,Nat.xor_div_two_pow,
    Nat.div_self p,xor_last] at h
  have g := Nat.mod_add_div j (2^k)
  unfold partner
  simp only [low_bit,Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not]
  by_cases e : j/2^k%2=1
  · rw [if_pos e] at h
    rw [if_neg (not_not.mpr e)]
    have a : 1 ≤ j/2^k := e ▸ Nat.mod_le (j/2^k) 2
    have u := congrArg (fun m => (2:ℕ)^k*m) (Nat.sub_add_cancel a)
    simp only [mul_add,mul_one] at u
    omega
  rw [if_neg e,mul_add,mul_one] at h
  rw [if_pos e]
  omega

variable {n : ℕ}
abbrev Register (n : ℕ) := Fin n → Bool

def bits (n : ℕ) : Fin (2^n) ≃ Register n :=
  Equiv.ofBijective (fun j k => j.val.testBit k.val) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by simp [Register]⟩
    intro i j h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases a : k<n
    · exact congrFun h ⟨k,a⟩
    have b := Nat.pow_le_pow_right (by decide : 0<2) (le_of_not_gt a)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le i.isLt b),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le j.isLt b)])

def bitMate (k : Fin n) := mate (by positivity : 0 < 2^k.val)
  (bit_divisors.mpr ⟨k.val,k.isLt,rfl⟩ : 2*2^k.val ∣ 2^n)

theorem flip_bits (k : Fin n) (i : Fin (2^n)) (h : Fin n) :
    bits n (bitMate k i) h = if k=h then !(bits n i h) else bits n i h := by
  change (partner (2^k.val) i.val).testBit h.val =
    if k=h then !(i.val.testBit h.val) else i.val.testBit h.val
  rw [partner_bits,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases a : k=h
  · simp [a]
  simp [a,show k.val ≠ h.val from fun w => a (Fin.ext w)]

abbrev Rest (k : Fin n) := {j : Fin n // j ≠ k} → Bool

def splitBit (k : Fin n) : Fin (2^n) ≃ Bool × Rest k :=
  (bits n).trans (Equiv.piSplitAt k (fun _ => Bool))

theorem flip_register (k : Fin n) (i : Fin (2^n)) :
    splitBit k (bitMate k i) = (!(splitBit k i).1,(splitBit k i).2) := by
  apply Prod.ext
  · exact (flip_bits k i k).trans (if_pos rfl)
  funext j
  exact (flip_bits k i j.val).trans (if_neg (Ne.symm j.property))

end ClockFlow.Rungs
