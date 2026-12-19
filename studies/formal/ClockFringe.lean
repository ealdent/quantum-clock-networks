import Formal.ClockMatchingRule

/-!
A two-qubit example with a single excitation shared across the hands.
The coherence measured at a given lag is complex, so its two quadratures
can distinguish both the size and the sign of the relative displacement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands

open scoped ComplexConjugate

def phase (z : ℂ) (h : Complex.normSq z = 1) : Gate Bool where
  entry i j := if i = j then (if i then z else 1) else 0
  unit := by
    intro j k; cases j <;> cases k <;> simp [Complex.mul_conj,h]

def amp : ℂ := (Real.sqrt (1/2) : ℝ)
def twins : Spin Bool Bool := fun i => if i.1 = i.2 then 0 else amp

theorem amp_sq : amp * conj amp = 1/2 := by
  unfold amp
  rw [Complex.conj_ofReal,← Complex.ofReal_mul,← sq,Real.sq_sqrt (by norm_num)]
  norm_num

theorem twins_unit : weight twins = 1 := by
  apply Complex.ofReal_injective
  simp [weight,Fintype.sum_prod_type,twins,← Complex.mul_conj,amp_sq]
  norm_num

variable (z : ℂ) (h : Complex.normSq z = 1)

theorem clock_step (u : Spin Bool Bool) (i : Bool × Bool) :
    first (phase z h) u i = (if i.1 then z else 1) * u i ∧
    second (phase z h) u i = (if i.2 then z else 1) * u i := by
  obtain ⟨a,b⟩ := i
  cases a <;> cases b <;> simp [first,second,Gate.apply,phase]

theorem aligned : Matched (phase z h) (phase z h) twins := by
  refine ⟨z,h,?_⟩
  funext i
  rw [show evolve (phase z h) (phase z h) 1 1 twins =
    first (phase z h) (second (phase z h) twins) from rfl,(clock_step ..).1,(clock_step ..).2]
  obtain ⟨a,b⟩ := i
  cases a <;> cases b <;> simp [twins]

theorem phase_reading (a b : ℕ) (u : Spin Bool Bool) (i : Bool × Bool) :
    evolve (phase z h) (phase z h) a b u i =
      (if i.1 then z else 1)^a * (if i.2 then z else 1)^b * u i := by
  induction a with
  | zero =>
    induction b with
    | zero => simp [evolve]
    | succ b ih => rw [next_second,(clock_step ..).2,ih,pow_succ]; ring
  | succ a ih => rw [next_first,(clock_step ..).1,ih,pow_succ]; ring

variable {n B} [NeZero (n:ℕ)] [Fact (2 < n)] [Fintype (B:Type)]
variable (f : Policy (Circle.graph n) B)

def pulseState := state (phase z h) (phase z h) f twins

def fringe (u : Base n B → Spin Bool Bool) (P : ℕ → ℕ → ℝ) :=
  2 * reduce u P (true,false) (false,true)

theorem fringe_at (d : ℕ) :
    fringe (pulseState z h f) (lag d) = (mass n d:ℂ) * z^d := by
  rw [fringe,pulseState,relative _ _ _ _ twins_unit (aligned z h),phase_reading,phase_reading]
  simp only [twins,Bool.true_eq_false,Bool.false_eq_true,if_false,if_true,pow_zero,one_pow,mul_one,one_mul]
  linear_combination (2 * (mass n d:ℂ) * z^d) * amp_sq

theorem fringe_back (d : ℕ) :
    fringe (pulseState z h f) (fun a b => lag d b a) = (mass n d:ℂ) * conj (z^d) := by
  rw [fringe,pulseState,relative_reverse _ _ _ _ twins_unit (aligned z h),
    phase_reading,phase_reading]
  simp only [twins,Bool.true_eq_false,Bool.false_eq_true,if_false,if_true,pow_zero,one_pow,mul_one,one_mul,map_mul]
  linear_combination (2 * (mass n d:ℂ) * conj (z^d)) * amp_sq

end ClockNetwork.Hands
