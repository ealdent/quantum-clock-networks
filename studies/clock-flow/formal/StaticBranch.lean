import ClockFlow.StaticMenu

/-! The selection test on Kraus coordinates. The phases of the
individual Kraus vectors are immaterial. -/
noncomputable section
namespace ClockFlow.Static
open scoped ComplexConjugate
open Finset
variable {I S L : Type*} [Fintype S] [Fintype L]

abbrev Table (I : Type*) := I → I → ℂ

def coeff (A : L → Table I) : Kernel I :=
  fun a b c d => ∑ l, A l a b * conj (A l c d)

def rephase (θ : I → ℝ) (A : Table I) : Table I :=
  fun a b => A a b * phase (θ a - θ b)

theorem phase_diff (x y : ℝ) :
    phase x * conj (phase y) = phase (x-y) := by
  simp only [phase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

theorem conjugate (θ : I → ℝ) (A : L → Table I) (a b c d : I) :
    coeff (fun l => rephase θ (A l)) a b c d =
      coeff A a b c d * phase (weight θ a b c d) := by
  unfold coeff
  rw [sum_mul]
  refine sum_congr rfl fun l _ => ?_
  simp only [rephase,map_mul]
  rw [
    show weight θ a b c d = (θ a-θ b)-(θ c-θ d) from by unfold weight; ring,
    ← phase_diff (θ a-θ b) (θ c-θ d)]
  ring

omit [Fintype S] in
theorem natural (A : S → L → Table I)
    (menu : ∀ s θ, ∃ r, coeff (fun l => rephase θ (A s l)) = coeff (A r)) :
    Fits (fun s => coeff (A s)) 0 := by
  intro s θ
  obtain ⟨r,h⟩ := menu s θ
  refine ⟨r,fun a b c d => ?_⟩
  rw [← conjugate,h,sub_self,norm_zero]

def single (A : Table I) : Kernel I := fun a b c d => A a b * conj (A c d)

def Diagonal (A : Table I) := ∀ a b, a ≠ b → A a b = 0

variable {A : S → Table I} {a b c d : I}

theorem single_support (h : Fits (fun s => single (A s)) 0) (s : S)
    (ne : a ≠ b) (live : A s a b ≠ 0) (other : A s c d ≠ 0) : a = c ∧ b = d := by
  by_contra g
  have f := selection h s (show ¬ Aligned a b c d from by unfold Aligned; grind)
  exact mul_ne_zero live ((map_ne_zero conj).mpr other) f

theorem one_or_diagonal (h : Fits (fun s => single (A s)) 0) (s : S) :
    Diagonal (A s) ∨ ∃ a b, a ≠ b ∧ ∀ c d, A s c d ≠ 0 → a = c ∧ b = d := by
  by_cases u : Diagonal (A s)
  · exact Or.inl u
  unfold Diagonal at u
  push Not at u
  obtain ⟨i,j,e,k⟩ := u
  exact Or.inr ⟨i,j,e,fun _ _ => single_support h s e k⟩

theorem entry_bound [Fintype I] {ε : ℝ} (h : Fits (fun s => single (A s)) ε)
    (s : S) (ne : a ≠ b)
    (unit : ∑ d, ‖A s b d‖^2 = 1) :
    ‖A s a b‖^2 ≤ Fintype.card I * (Fintype.card S * ε)^2 := by
  have h₁ (d : I) : ‖A s a b‖ * ‖A s b d‖ ≤ Fintype.card S * ε := by
    have k := bound h s (show ¬ Aligned a b b d by simp [Aligned,ne])
    simpa [single,norm_mul] using k
  calc
    _ = ∑ d, (‖A s a b‖ * ‖A s b d‖)^2 := by
      simp only [mul_pow,← mul_sum,unit,mul_one]
    _ ≤ ∑ _ : I, (Fintype.card S * ε)^2 :=
      sum_le_sum fun d _ => pow_le_pow_left₀ (by positivity) (h₁ d) _
    _ = _ := by simp

theorem reversible [Fintype I] (h : Fits (fun s => single (A s)) 0)
    (s : S) (unit : ∀ b, ∑ d, ‖A s b d‖^2 = 1) : Diagonal (A s) := by
  intro a b ne
  have g := entry_bound h s ne (unit b)
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0)] at g
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (A s a b)])

theorem no_first_move [Fintype I] (h : Fits (fun s => single (A s)) 0)
    (s : S) (unit : ∀ b, ∑ d, ‖A s b d‖^2 = 1)
    (X : Table I) (x : Diagonal X) :
    branch (single (A s)) X = X := by
  have diag := reversible h s unit
  funext i j
  by_cases u : i = j
  · subst j
    have h₂ := unit i
    rw [sum_eq_single i] at h₂
    · rw [populations h s X, sum_eq_single i]
      · simp only [single,Complex.mul_conj,Complex.normSq_eq_norm_sq,h₂,
          Complex.ofReal_one,one_mul]
      · intro k _ ne
        simp [single,diag i k (Ne.symm ne)]
      · simp
    · intro k _ ne
      simp [diag i k (Ne.symm ne)]
    · simp
  rw [invisible h s X x u, x _ _ u]

end ClockFlow.Static
