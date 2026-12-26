import ClockFlow.GroundMaximum
import ClockFlow.MeterOutput

/-! A register ray can be tested without choosing a register basis.
Every slice is a scalar multiple of identity against a blank slice. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexConjugate
variable {I L : Type*} [DecidableEq I]

def port (I : Type*) [DecidableEq I] (v : L → ℂ) : Matrix (L × I) I ℂ :=
  Matrix.of fun x i => v x.1 * (1 : Obs I) x.2 i

def anchor (L : Type*) (a : Option L) : ℂ :=
  match a with
  | none => 1
  | some _ => 0

omit [DecidableEq I] in
theorem at_blank : anchor L none = 1 := rfl

omit [DecidableEq I] in
theorem off_blank (l : L) : anchor L (some l) = 0 := rfl

theorem empty_row (a i : I) : blank I L (none,a) i = (1 : Obs I) a i := rfl

theorem idle_row (l : L) (a i : I) : blank I L (some l,a) i = 0 := rfl

omit [DecidableEq I] in
theorem no_return (K : L → Obs I) (a i : I) : output K (none,a) i = 0 := rfl

omit [DecidableEq I] in
theorem branch_row (K : L → Obs I) (l : L) (a i : I) :
    output K (some l,a) i = K l a i := rfl

theorem anchor_blank (I L : Type*) [DecidableEq I] :
    port I (anchor L) = blank I L := by
  ext x i : 1
  rcases x with ⟨_|l,a⟩ <;> simp [port,empty_row,idle_row,at_blank,off_blank]

theorem port_sub (v w : L → ℂ) (c : ℂ) :
    port I v - c • port I w = port I (v - c • w) := by
  ext x i : 1
  simp [port,sub_mul,mul_assoc]

variable [Fintype I] [Fintype L]

theorem port_overlap (v w : L → ℂ) :
    (port I v)ᴴ * port I w = bracket v w • (1 : Obs I) := by
  ext i j : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type,smul_apply,bracket,smul_eq_mul,sum_mul]
  apply sum_congr rfl
  intro l _
  rw [sum_eq_single i]
  · simp [port,← starRingEnd_apply,mul_assoc]
  · intro k _ n
    simp [port,n]
  simp

theorem port_unit {v : L → ℂ} (h : bracket v v = 1) :
    (port I v)ᴴ * port I v = 1 := by rw [port_overlap,h,one_smul]

omit [Fintype I] [Fintype L] in
theorem port_inj [Nonempty I] {v w : L → ℂ} {c : ℂ} (h : port I v = c • port I w) :
    v = c • w := by
  obtain ⟨i⟩ := ‹Nonempty I›
  funext l
  have t := congrArg (fun M : Matrix (L × I) I ℂ => M (l,i) i) h
  simpa [port] using t

theorem selected (v : Option L → ℂ) :
    (blank I L)ᴴ * port I v = v none • (1 : Obs I) := by
  rw [← anchor_blank,port_overlap]
  simp [bracket,Fintype.sum_option,at_blank,off_blank]

theorem on_output (K : L → Obs I) (v : Option L → ℂ) :
    (port I v)ᴴ * output K = ∑ l, conj (v (some l)) • K l := by
  ext i j : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_option,Matrix.sum_apply]
  simp [port,no_return,branch_row,← starRingEnd_apply,one_apply,apply_ite conj,mul_ite,ite_mul]

theorem zero_trace {K : L → Obs I} (t : ∀ l, trace (K l) = 0) (v : Option L → ℂ) :
    trace ((port I v)ᴴ * output K) = 0 := by
  rw [on_output,trace_sum]
  simp [trace_smul,t]

end ClockFlow.GroundRelation
