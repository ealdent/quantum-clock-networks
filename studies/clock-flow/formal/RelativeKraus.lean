import ClockFlow.RelativeFreedom
import ClockFlow.MeterTheorem

/-! Implement any finite instrument with one extra column for
the complement. The extra column has zero action on encoded inputs. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {T : Matrix J I ℂ} {A B : Obs I} {P Q : Obs J}

variable {L O : Type*} [Fintype L] {K : L → Obs I}

def extra (T : Matrix J I ℂ) (K : L → Obs I) (l : Option L) :=
  l.elim (outside T) (fun k => onlySide T (K k))

omit [DecidableEq I] [Fintype J] [Fintype L] in
theorem absent (T : Matrix J I ℂ) (K : L → Obs I) : extra T K none = outside T := rfl

omit [DecidableEq I] [Fintype J] [Fintype L] in
theorem present (T : Matrix J I ℂ) (K : L → Obs I) (l : L) :
    extra T K (some l) = onlySide T (K l) := rfl

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem add_branches (T : Matrix J I ℂ) (K : L → Obs I) :
    ∑ l, onlySide T (K l) = onlySide T (∑ l, K l) := by
  simp only [onlySide,Matrix.mul_sum,Matrix.sum_mul]

theorem complete (h : Tᴴ*T=1) (u : Complete K) : Complete (extra T K) := by
  unfold Complete
  rw [Fintype.sum_option,absent,outside_adj]
  have v : outside T * outside T = outside T := (complement (side_ok h)).2
  simp only [present,embed_adj,product h,v]
  rw [add_branches,u,one_side,outside,sub_add_cancel]

omit [Fintype L] in
theorem active (h : Tᴴ*T=1) (K : L → Obs I) (l : L) (M : Obs I) :
    extra T K (some l) * onlySide T M * (extra T K (some l))ᴴ =
      onlySide T (K l * M * (K l)ᴴ) := by
  rw [present,embed_adj,product h,product h]

omit [Fintype L] in
theorem inactive (h : Tᴴ*T=1) (K : L → Obs I) (M : Obs I) :
    extra T K none * onlySide T M * (extra T K none)ᴴ = 0 := by
  rw [absent,onlySide,← Matrix.mul_assoc (outside T),← Matrix.mul_assoc (outside T),
    outside_zero h,Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul]

omit [Fintype L] in
theorem extra_conserved (q : Q.IsHermitian) (z : Q*T=0) (K : L → Obs I) (l : Option L) :
    Q * extra T K l = extra T K l * Q := by
  cases l with
  | none => exact conserve_rest q z
  | some i => exact conserve q z (K i)

theorem allowed [Fintype O] [DecidableEq O] {e : J → ℝ}
    (h : Tᴴ*T=1) (u : Complete K) (z : energy e * T = 0) (tag : Option L → O) :
    Instrument e (table (extra T K) tag) := by
  have p : (energy e).IsHermitian := by
    rw [IsHermitian]
    ext a b : 1
    by_cases t : a = b <;> simp [energy,t,Ne.symm]
  have v : Simple e (fun _ => 0) (extra T K) := by
    intro l i j n
    exact (zero_add _).trans ((commute.mpr (extra_conserved p z K l)) i j n)
  exact instrument_of_columns tag v (complete h u)

end ClockFlow.RelativeCode
