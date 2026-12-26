import ClockFlow.QubitState

/-! Transfer the Euclidean optimum to a classical label and a qubit.
The observable on each occupied block has eigenvalues in {-1,1}. -/
noncomputable section
namespace ClockFlow.Spin
open Real Arrow FiniteSignal Gallery Finset
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] {N j k : ℕ}

open Matrix
open scoped Matrix ComplexOrder

def rad (N : ℕ) (i : Fin (N+1)) := √(mass N i)
def bias (N : ℕ) (i : Fin (N+1)) := sin (right (turns N i))

theorem label_pos (N : ℕ) (i : Fin (N+1)) : 0 < rad N i :=
  sqrt_pos.mpr (mass_pos (Nat.le_of_lt_succ i.isLt))

theorem state_law (N : ℕ) :
    (∑ i : Fin (N+1), (rad N i)^2) = 1 ∧
    ∀ i, 0 < rad N i ∧ (state (bias N i)).PosSemidef ∧ (state (bias N i)).trace = 1 := by
  refine ⟨?_,fun i => ⟨label_pos _ _,density _ (abs_sin_le_one _)⟩⟩
  rw [← total N,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => sq_sqrt (mass_pos (Nat.le_of_lt_succ i.isLt)).le

def localRead (x : Space (Fin (N+1))) (i : Fin (N+1)) := x i / rad N i

def expect (x y : Space (Fin (N+1))) :=
  ∑ i : Fin (N+1), ((rad N i:ℂ)^2) * pair (bias N i) (localRead x i) (localRead y i)

theorem traces (x y : Space (Fin (N+1))) :
    (expect x y).re = inner ℝ x y ∧ (expect x y).im = inner ℝ x ((sector N).R y) := by
  have h (i : Fin (N+1)) :
      ((rad N i:ℂ)^2) * pair (bias N i) (localRead x i) (localRead y i) =
      pair (bias N i) (x i) (y i) := by
    have e : (rad N i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (label_pos N i).ne'
    simp [pair,trace_fin_two,state,Matrix.mul_apply,Fin.sum_univ_two,dial,localRead,map_div₀]
    field_simp
  unfold expect
  simp_rw [h]
  constructor
  · rw [Complex.re_sum,PiLp.inner_apply]
    exact sum_congr rfl fun i _ => (covariance _ _ _).1
  rw [Complex.im_sum,PiLp.inner_apply]
  exact sum_congr rfl fun i _ => (covariance (bias N i) (x i) (y i)).2

def binaryAt (x : Space (Fin (N+1))) := ∀ i,
  (dial (localRead x i)).IsHermitian ∧ dial (localRead x i) * dial (localRead x i) = 1

theorem is_binary {x : Space (Fin (N+1))} (h : ∀ i, ‖x i‖ = rad N i) : binaryAt x := by
  intro i
  refine ⟨hermitian _,binary _ ?_⟩
  rw [localRead,norm_div,Complex.norm_real,Real.norm_eq_abs,h,
    abs_of_pos (label_pos _ _),div_self (label_pos _ _).ne']

theorem local_norm (N : ℕ) (r : ℕ → ℝ) (i : Fin (N+1)) : ‖port N r i‖ = rad N i := by
  rw [port,PiLp.toLp_apply,norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _)]
  rfl

theorem invariant (t : ι → ℝ) (x : Space ι) (n : ℤ) (i : ι) :
    ‖tick (polar t).U n x i‖ = ‖x i‖ := by
  have u (y : Space ι) :
      ‖(polar t).U y i‖ = ‖y i‖ := by
    rw [Polar.operator,PiLp.neg_apply,norm_neg,phase,phase,norm_mul,unit,norm_mul,unit,
      one_mul,one_mul]
  induction n using Int.induction_on with
  | zero => rw [origin]
  | succ n ih => rw [Polar.translated,u,ih]
  | pred n ih =>
    rw [← u (tick _ _ _),← Polar.translated,sub_add_cancel,ih]

theorem experiments (N : ℕ) :
    ∃ a b : Space (Fin (N+1)), binaryAt b ∧
      (∀ n : ℤ, binaryAt (tick (sector N).U n a)) ∧
      (∀ k : ℕ, k < N → (expect b (tick (sector N).U k a)).im = 0) ∧
      (expect b (tick (sector N).U (-1) a)).im = 1/(2*price N) := by
  obtain ⟨b,h,_,_,v,w⟩ := optimum N
  refine ⟨port N 0,b,is_binary ?_,fun n => is_binary ?_,fun k p => ?_,?_⟩
  · intro i
    rw [← tuned_norm (turns N) b i]
    change ‖(sector N).tune b i‖ = _
    rw [h,local_norm]
  · intro i
    unfold sector
    rw [invariant,local_norm]
  · exact (traces _ _).2.trans (v k p)
  exact (traces _ _).2.trans w

end ClockFlow.Spin
