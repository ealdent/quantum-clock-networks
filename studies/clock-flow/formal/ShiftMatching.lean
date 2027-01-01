import ClockFlow.ShiftOccupancy

/-! Only compensating energy gaps can expose the phase of one clock.
An occupied joint sector is enough, regardless of how many of its basis
labels have nonzero weight. -/
noncomputable section
namespace ClockFlow.Shifts
open Matrix Finset Conserving Repeat
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {I D J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {U V A B R : Operator I} {i j : I} {e : D → I → ℂ} {u v p : I → ℂ}
variable {s : I → ℝ} {r : J → ℝ} {W : Operator (I × J)} {t : ℝ}

def total (s : I → ℝ) (r : J → ℝ) (_ : Unit) (i : I × J) : ℂ := ↑(s i.1+r i.2)

def phase (t x : ℝ) := Complex.exp ((t*x:ℝ)*Complex.I)

def left (s : I → ℝ) (t : ℝ) (i : I × J) := phase t (s i.1)
def right (r : J → ℝ) (t : ℝ) (i : I × J) := phase t (r i.2)

theorem phase_length (t x : ℝ) : ‖phase t x‖=1 := Complex.norm_exp_ofReal_mul_I _

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem same_sum (a b : I × J) :
    same (total s r) a b ↔ s a.1-s b.1=r b.2-r a.2 := by
  constructor
  · intro h
    have g := h ()
    rw [total,total,Complex.ofReal_inj] at g
    linarith
  intro g _
  rw [total,total,Complex.ofReal_inj]
  linarith

theorem relative (n : 0 ≤ W) (w : W ∈ symmetries (charges (total s r))) (t : ℝ) :
    possibleSignal (charges (total s r)) W (diagonal (left s t)) 1 ↔
      ∃ (i k : I) (a b : J), s i-s k=r b-r a ∧ W (k,b) (k,b)≠0 ∧ phase t (s i)≠phase t (s k) := by
  have g := diag_allowed (total s r) (u:=left s t) (fun _ => phase_length _ _)
  rw [← record_test g (idle _) n w,phase_test (u:=left s t) (fun _ => phase_length _ _) n w]
  push_neg
  constructor
  · rintro ⟨⟨i,a⟩,⟨k,b⟩,m,y,z⟩
    exact ⟨i,k,a,b,(same_sum _ _).mp m,y,z⟩
  rintro ⟨i,k,a,b,m,y,z⟩
  exact ⟨(i,a),(k,b),(same_sum _ _).mpr m,y,z⟩

end ClockFlow.Shifts
