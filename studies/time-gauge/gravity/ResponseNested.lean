import ResponseError

/-! # The response of an arbitrary fixed word of prescribed half-lapses -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

def act (B A : Op) : Op := Complex.I • br B A

def word (H : R → Op) (A : Op) : List R → Op
  | [] => A
  | r :: rs => act (H r) (word H A rs)

variable {u : Interaction} {κ b d δ : ℝ} {A : Op} {f : ℝ → Op}

theorem Degree.word {n : ℕ} (h : Degree n A) (κ : ℝ) (rs : List R) :
    Degree n (Response.word (core κ) A rs) := by
  induction rs with
  | nil => exact h
  | cons r _ ih => exact (ih.preserve (core_preserves κ r)).smul Complex.I

theorem Error.br_difference (h : Model u κ b d) (a : Degree 0 A)
    (small : δ ≤ 4/3) (odd : b = 0 ∨ δ ≤ 1) (r : R) :
    Error δ (fun t => br (scaled t u 0 r) A - br (core κ r) A) := by
  have c : Error δ (fun t => ex (-t) • br (cubic b r) A) := by
    rcases odd with hb|hb
    · simp only [cubic,coeffOp,hb,zero_div,Complex.ofReal_zero,zero_smul,left_zero,smul_zero]
      exact zero
    · simpa only [neg_one_mul] using
        term (δ := δ) 1 (a.preserve (cubic_preserves b r)) (by simpa using hb)
  have g : Error δ (fun t => ex (-4/3*t) • br (mult (gradTerm r)) A) := by
    simpa only [neg_div] using
      term (δ := δ) (4/3) (a.preserve (.multiplier (gradTerm r))) (by simpa using small)
  have q : Error δ (fun t => ex (-2*t) • br (remnant d r) A) :=
    term 2 (a.second (remnant_second d r)) (by push_cast; linarith)
  have hR := (order_step a κ b d r).2.2.2.2 rfl
  have k (A B C D : Op) : A+B+C+D-A = B+C+D := by abel
  simp only [critical_eq h,left_add,left_smul,hR,smul_zero,zero_add,k]
  exact (c.add g).add q

theorem Error.step (e : Error δ (fun t => f t - A)) (h : Model u κ b d) (a : Degree 0 A)
    (small : δ ≤ 4/3) (odd : b = 0 ∨ δ ≤ 1) (r : R) :
    Error δ (fun t => act (scaled t u 0 r) (f t) - act (core κ r) A) := by
  have g := ((e.action h r).add (br_difference h a small odd r)).scale Complex.I
  have k (U V W : Op) : Complex.I • (U - V + (V - W)) = Complex.I • U - Complex.I • W := by
    rw [show U - V + (V - W) = U - W by abel]
    exact smul_sub Complex.I U W
  simp only [right_sub,k] at g
  exact g

theorem nested (h : Model u κ b d) (a : Degree 0 A) (rs : List R)
    (small : δ ≤ 4/3) (odd : b = 0 ∨ δ ≤ 1) :
    Error δ (fun t => word (scaled t u 0) A rs - word (core κ) A rs) := by
  induction rs with
  | nil =>
    have e : A - A = 0 := by abel
    simp only [word,e]
    exact .zero
  | cons r rs ih => exact ih.step h (a.word κ rs) small odd r

#print axioms Degree.word
#print axioms Error.br_difference
#print axioms Error.step
#print axioms nested

end ADM.Quantum.Response
