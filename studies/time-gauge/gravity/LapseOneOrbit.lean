import LapseOnePairing

/-! # The polynomial-orbit test of a single weak normal generator -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500
open Torus TorusSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : Study R (Torus.State μ F)} {a d : Ω → ℝ} {l p : R} {c : ℝ}

/-- The matrix element contains one normal operator. Powers are of the
bounded position insertion alone. -/
def entry (s : Study R (Torus.State μ F)) (l : R) (X : ℕ → s.D) (j k : ℕ) :=
  realPair (s.H l (X j)) (X k).val

/-- The contact density d includes the Born weight of the initial state.
The second difference evaluates [[H,A],A] between all powers on one
polynomial orbit. No product of two Hamiltonians occurs. -/
structure Orbit (s : Study R (Torus.State μ F)) (l p : R) (a d : Ω → ℝ) where
  X : ℕ → s.D
  start : X 0 = s.ψ
  first : X 1 = ⟨s.F p s.ψ.val,s.keeps p⟩
  power : ∀ j : ℕ, ∀ᵐ z ∂μ, (X j).val z = ((a z ^ j : ℝ) : ℂ) • s.ψ.val z
  back : ∀ᵐ z ∂μ, (s.base l p) z = (a z : ℂ) • s.H l s.ψ z
  symm : ∀ j k, entry s l X j k = entry s l X k j
  law : ∀ j k, entry s l X (j+2) k - 2 * entry s l X (j+1) (k+1) +
    entry s l X j (k+2) = ∫ z, a z ^ (j+k) * d z ∂μ

def Orbit.matrix (O : Orbit s l p a d) : Entries where
  h := entry s l O.X
  d n := ∫ z, a z ^ n * d z ∂μ
  symm := O.symm
  law := O.law


/-- Higher powers need only be in the Hilbert closure of the tested
domain. The form table has vector representatives on rows 0 and 1.
None is required on row 2 or higher. -/
structure Form (s : Study R (Torus.State μ F)) (l p : R) (a d : Ω → ℝ) where
  X : ℕ → s.D.topologicalClosure
  power : ∀ j : ℕ, ∀ᵐ z ∂μ, (X j).val z = ((a z ^ j : ℝ) : ℂ) • s.ψ.val z
  back : ∀ᵐ z ∂μ, (s.base l p) z = (a z : ℂ) • s.H l s.ψ z
  matrix : Entries
  zero : ∀ n, matrix.h 0 n = realPair (s.H l s.ψ) (X n).val
  one : ∀ n, matrix.h 1 n = realPair (s.hit l p) (X n).val
  charge : ∀ n, matrix.d n = ∫ z, a z ^ n * d z ∂μ

def Orbit.weak (O : Orbit s l p a d) : Form s l p a d where
  X j := ⟨(O.X j).val,s.D.le_topologicalClosure (O.X j).property⟩
  power := O.power
  back := O.back
  matrix := O.matrix
  zero n := by change entry s l O.X 0 n = _; rw [entry,O.start]
  one n := by change entry s l O.X 1 n = _; rw [entry,O.first]; rfl
  charge _ := rfl

variable (O : Form s l p a d)

theorem Form.successor (n : ℕ) :
    ∀ᵐ z ∂μ, (O.X (n+1)).val z = (a z:ℂ) • (O.X n).val z := by
  filter_upwards [O.power n,O.power (n+1)] with z h h'
  rw [h',h,pow_succ',Complex.ofReal_mul,mul_smul]

theorem Form.difference (n : ℕ) :
    (∫ z, a z ^ n * row (s.velocity l p) s.ψ.val z ∂μ) =
      O.matrix.h 1 n - O.matrix.h 0 (n+1) := by
  rw [integral_congr_ae (row_scale _ (O.power n)),row_mean]
  have he := row_move (O.successor n) O.back
  rw [O.one,O.zero,← he]
  simp only [Study.velocity,realPair,
    inner_sub_left,Complex.sub_re]

include O in
theorem Form.moments (ha : Variable a) (hd : Integrable d μ) (c : ℝ) :
    Moments μ a (fun z => -2*c * row (s.velocity l p) s.ψ.val z) (fun z => c * d z) := by
  refine ⟨ha, (row_int _ _).const_mul _, hd.const_mul _, fun n => ?_⟩
  simp_rw [mul_left_comm ((a _) ^ n) (-2*c),mul_left_comm ((a _) ^ (n-1)) c,
    integral_const_mul]
  rw [O.difference]
  have h := O.matrix.first n
  rw [O.charge] at h
  linear_combination c*h

#print axioms Form.successor
#print axioms Form.difference
#print axioms Form.moments

end ADM.LapseShell.One
