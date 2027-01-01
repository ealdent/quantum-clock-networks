import SplitWickPair

/-! # Site and component labels for real grid quadratures -/
noncomputable section
namespace ADM.SplitWick.Grid
variable {α κ : Type}

/-- Site, real tensor component, then false for Q and true for P. -/
abbrev Label (α κ : Type) := α × (κ × Bool)

def mode (a : Label α κ) : α × κ := (a.1,a.2.1)

def lowerCoeff (s : ℝ) (a : Label α κ) : ℂ :=
  if a.2.2 then -(Complex.I * (s:ℂ)) else (s:ℂ)

def raiseCoeff (s : ℝ) (a : Label α κ) : ℂ :=
  if a.2.2 then Complex.I * (s:ℂ) else (s:ℂ)

variable [DecidableEq α] [DecidableEq κ]

def C (s : ℝ) (a b : Label α κ) : ℂ :=
  if a.1 = b.1 ∧ a.2.1 = b.2.1 then
    match a.2.2, b.2.2 with
    | false, false => (s:ℂ)^2
    | true, true => (s:ℂ)^2
    | false, true => Complex.I * (s:ℂ)^2
    | true, false => -(Complex.I * (s:ℂ)^2)
  else 0

theorem C_factor (s : ℝ) (a b : Label α κ) :
    C s a b = if mode a = mode b then lowerCoeff s a * raiseCoeff s b else 0 := by
  simp only [C,mode,Prod.mk.injEq]
  split
  · rcases a with ⟨x,i,_|_⟩ <;> rcases b with ⟨y,j,_|_⟩ <;>
      simp [lowerCoeff,raiseCoeff] <;> ring_nf
    simp [Complex.I_sq]
  · rfl

theorem C_other (s : ℝ) {a b : Label α κ} (h : a.1 ≠ b.1) : C s a b = 0 := by
  simp [C,h]

theorem C_other_component (s : ℝ) {a b : Label α κ} (h : a.2.1 ≠ b.2.1) : C s a b = 0 := by
  simp [C,h]

theorem C_qp (s : ℝ) (x : α) (i : κ) :
    C s (x,i,false) (x,i,true) - C s (x,i,true) (x,i,false) = Complex.I * (2*(s:ℂ)^2) := by
  simp [C]
  ring

#print axioms C_factor
#print axioms C_other
#print axioms C_other_component
#print axioms C_qp
end ADM.SplitWick.Grid
