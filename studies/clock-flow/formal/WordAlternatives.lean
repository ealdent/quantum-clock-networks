import ClockFlow.WordPermute

/-! Identical total energy, state, source and target. The internal
decomposition decides which changes respect locality. -/
noncomputable section
namespace ClockFlow.Rungs
open Matrix
variable {n : ℕ} (e : Equiv.Perm (Register n))

theorem carried (V : Op (2^n)) (s : Register n) :
    changeTerms e V *ᵥ word s = rearrange e *ᵥ (V *ᵥ word (e.symm s)) := by
  change (rearrange e * V * rearrange e.symm) *ᵥ word s = _
  rw [← mulVec_mulVec,← mulVec_mulVec,realizes]

theorem fixed_line (z : e (emptyWord n)=emptyWord n) :
    changeTerms e (flat _) = flat _ := by
  apply word_ext
  intro s
  rw [carried,word_sector,word_sector]
  by_cases h : s=emptyWord n
  · subst s
    rw [if_pos (by rw [Equiv.symm_apply_eq,z]),realizes,Equiv.apply_symm_apply,if_pos rfl]
  rw [if_neg (by rwa [Equiv.symm_apply_eq,z]),mulVec_zero,if_neg h]

theorem fixed_data (z : e (emptyWord n)=emptyWord n) :
    changeTerms e (cost _)+changeTerms e (other _) = cost (2^n) + other (2^n) ∧
    changeTerms e (density _) = density _ := by
  constructor
  · rw [← map_add,resolved,map_add,map_smul,map_one,fixed_line e z]
  have t : changeTerms e (ground _) = ground _ := by rw [ground,map_sub,map_one,fixed_line e z]
  unfold density
  conv_rhs => rw [← t]
  change rearrange e * _ * rearrange e.symm = _ • (rearrange e * _ * rearrange e.symm)
  rw [Matrix.mul_smul,Matrix.smul_mul]

def Available (f : StarAlgEquiv ℂ (Op (2^n)) (Op (2^n))) (s t : Register n) :=
  ∃ V, Built n V ∧ f V *ᵥ word s = word t

theorem carried_order (s t : Register n) :
    Available (changeTerms e) s t ↔ Keeps (e.symm s) (e.symm t) := by
  rw [exact_reach]
  constructor
  · rintro ⟨V,b,h⟩
    rw [carried] at h
    have g := congrArg (fun v => rearrange e.symm *ᵥ v) h
    simp only [mulVec_mulVec,← Matrix.mul_assoc,undo,one_mul,realizes] at g
    exact ⟨V,b,g⟩
  rintro ⟨V,b,h⟩
  exact ⟨V,b,by rw [carried,h,realizes,Equiv.apply_symm_apply]⟩

def srcWord : Register 2 := fun i => decide (i=0)
def tgtWord : Register 2 := fun _ => true
def otherWord : Register 2 := fun i => decide (i=1)
def swapTarget := Equiv.swap tgtWord otherWord

theorem alternatives :
    changeTerms swapTarget (cost _) + changeTerms swapTarget (other _) =
      cost (2^2) + other (2^2) ∧
    changeTerms swapTarget (density _) = density _ ∧
    srcWord ≠ emptyWord 2 ∧ tgtWord ≠ emptyWord 2 ∧
    Available (changeTerms (Equiv.refl _)) srcWord tgtWord ∧
    ¬Available (changeTerms swapTarget) srcWord tgtWord := by
  have m : swapTarget (emptyWord 2)=emptyWord 2 := Equiv.swap_apply_of_ne_of_ne
    (by decide) (by decide)
  obtain ⟨g,h⟩ := fixed_data swapTarget m
  refine ⟨g,h,by decide,by decide,(carried_order _ _ _).mpr (fun _ _ => rfl),?_⟩
  rw [carried_order]
  have a : swapTarget.symm srcWord = srcWord := Equiv.swap_apply_of_ne_of_ne
    (by decide) (by decide)
  have b : swapTarget.symm tgtWord = otherWord := Equiv.swap_apply_left _ _
  rw [a,b]
  exact fun w => Bool.false_ne_true (w 0 rfl)

end ClockFlow.Rungs
