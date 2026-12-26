import ClockFlow.GroundPrepare

/-! An embedding of an entire data space in one stationary sector.
Pull a joint observable back to that space. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {T : Matrix J I ℂ} {A B : Obs I} {P Q : Obs J}

def pull (T : Matrix J I ℂ) (P : Obs J) := Tᴴ * P * T

def respects (T : Matrix J I ℂ) (P : Obs J) := P*T = T*pull T P

omit [DecidableEq I] [DecidableEq J] in
theorem prob (T : Matrix J I ℂ) (A : Obs I) (P : Obs J) :
    trace (P * onlySide T A) = trace (pull T P * A) := from_input T A P

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem embed_adj (T : Matrix J I ℂ) (A : Obs I) :
    (onlySide T A)ᴴ = onlySide T Aᴴ := by
  rw [onlySide,onlySide,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc]

section
omit [DecidableEq J]

theorem right (h : Tᴴ*T=1) (A : Obs I) : onlySide T A * T = T*A := by
  rw [onlySide,Matrix.mul_assoc,h,Matrix.mul_one]

theorem left (h : Tᴴ*T=1) (A : Obs I) : Tᴴ * onlySide T A = A*Tᴴ := by
  rw [onlySide,← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul]

theorem product (h : Tᴴ*T=1) (A B : Obs I) :
    onlySide T A * onlySide T B = onlySide T (A*B) := by
  conv_lhs => rhs; rw [onlySide]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,right h,Matrix.mul_assoc T A,onlySide]

theorem faithful (h : Tᴴ*T=1) (A : Obs I) : pull T (onlySide T A) = A := by
  rw [pull,left h,Matrix.mul_assoc,h,Matrix.mul_one]

theorem is_supported (h : Tᴴ*T=1) (A : Obs I) : respects T (onlySide T A) := by
  rw [respects,right h,faithful h]

theorem trace_eq (h : Tᴴ*T=1) (A : Obs I) : trace (onlySide T A) = trace A := by
  rw [onlySide,trace_mul_cycle,h,Matrix.one_mul]

end

omit [DecidableEq I] [DecidableEq J] in
theorem on_sector (c : carriedBy (side T) P) : onlySide T (pull T P) = P := by
  unfold carriedBy side at c
  unfold onlySide pull
  simpa only [Matrix.mul_assoc] using c

omit [DecidableEq J] in
theorem decoded_density (h : Tᴴ*T=1) (d : density P) (c : carriedBy (side T) P) :
    density (pull T P) := by
  refine ⟨d.1.conjTranspose_mul_mul_same _,?_⟩
  rw [← trace_eq h,on_sector c,d.2]

omit [DecidableEq I] [DecidableEq J] in
theorem action (u : respects T P) (A : Obs I) :
    P * onlySide T A * Pᴴ = onlySide T (pull T P * A * (pull T P)ᴴ) := by
  have e : Tᴴ * Pᴴ = (pull T P)ᴴ * Tᴴ := by
    simpa only [conjTranspose_mul] using congrArg Matrix.conjTranspose (show P*T=T*pull T P from u)
  unfold respects at u
  rw [onlySide,onlySide,← Matrix.mul_assoc,← Matrix.mul_assoc,u,Matrix.mul_assoc _ Tᴴ,e]
  simp only [Matrix.mul_assoc]

end ClockFlow.RelativeCode
