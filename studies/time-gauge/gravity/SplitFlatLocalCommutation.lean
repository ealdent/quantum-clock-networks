import SplitFlatLocalBase

/-! # Commutator directions and their local support on displaced Wick words -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM Repeat
variable {n : ℕ}

private theorem raw_varies (a : Addr n Slot) :
    Varies (Fock n) ((Fock n).φ a) (symp n a) := by
  intro b
  rw [act_def,Family.ccr,W.quantum_law n Slot,smul_smul,←mul_assoc,neg_mul,
    Complex.I_mul_I,neg_neg,one_mul]

private theorem sub_varies (a b : Addr n Slot) :
    Varies (Fock n) ((Fock n).φ a - (Fock n).φ b) (fun c => symp n a c - symp n b c) := by
  intro c
  rw [act_flip,map_sub,act_flip ((Fock n).φ c),act_flip ((Fock n).φ c),
    raw_varies,raw_varies,Complex.ofReal_sub,sub_smul]
  abel

theorem minusP_varies (x : Cell n) :
    Varies (Fock n) (minusP x) (fun a => count n * pulse x a) := by
  intro a
  rw [minusP,sub_varies]
  have he : symp n (x,(2,2),true) a - symp n (x,(1,1),true) a = count n * pulse x a := by
    rcases a with ⟨y,⟨i,j⟩,b⟩
    by_cases h : x = y
    · subst y
      cases b <;> fin_cases i <;> fin_cases j <;> simp +decide [symp,pulse,pol]
    simp [symp,pulse,h,Ne.symm h]
  simp only [he]

private theorem test_varies (x : Cell n) :
    Varies (Fock n) (test x) (fun c => symp n (x,(1,1),false) c - symp n (x,(2,2),false) c) :=
  sub_varies _ _

theorem minusP_test (x y : Cell n) (h : x ≠ y) : Repeat.act (minusP x) (test y) = 0 := by
  rw [test,map_sub,minusP_varies,minusP_varies]
  simp [pulse,Ne.symm h]

theorem minusP_self (x y : Cell n) : Repeat.act (minusP x) (minusP y) = 0 := by
  rw [show minusP y = (Fock n).φ (y,(2,2),true) - (Fock n).φ (y,(1,1),true) from rfl,
    map_sub,minusP_varies,minusP_varies]
  simp [pulse]

theorem test_self (x y : Cell n) : Repeat.act (test x) (test y) = 0 := by
  rw [show test y = (Fock n).φ (y,(1,1),false) - (Fock n).φ (y,(2,2),false) from rfl,
    map_sub,test_varies,test_varies]
  simp [symp]

private theorem translated {Z : Repeat.End} {v : Raw n} (h : Varies (Fock n) Z v)
    (z : Raw n) (d : ℝ) :
    Varies (Semi.displaced (Fock n) z d) Z (fun a => d * v a) := by
  intro a
  rw [Semi.displaced_φ,map_add,map_smul,map_smul,act_right,smul_zero,zero_add,h,
    smul_smul,Complex.ofReal_mul]

variable {l : List (Addr n Slot)} (z : Raw n) (d : ℝ) (x : Cell n)

theorem test_cold (hl : cold l) :
    Repeat.act (test x) ((Semi.displaced (Fock n) z d).W l) = 0 := by
  rw [(translated (test_varies x) z d).word]
  apply contract_zero
  intro a ha
  simp [symp,hl a ha]

theorem test_elsewhere (hl : ∀ a ∈ l, a.1 ≠ x) :
    Repeat.act (test x) ((Semi.displaced (Fock n) z d).W l) = 0 := by
  rw [(translated (test_varies x) z d).word]
  apply contract_zero
  intro a ha
  simp [symp,Ne.symm (hl a ha)]

theorem minusP_elsewhere (hl : ∀ a ∈ l, a.1 ≠ x) :
    Repeat.act (minusP x) ((Semi.displaced (Fock n) z d).W l) = 0 := by
  rw [(translated (minusP_varies x) z d).word]
  apply contract_zero
  intro a ha
  simp [pulse,hl a ha]

#print axioms minusP_varies
#print axioms minusP_test
#print axioms minusP_self
#print axioms test_self
#print axioms test_cold
#print axioms test_elsewhere
#print axioms minusP_elsewhere
end ADM.Split.FlatPair
