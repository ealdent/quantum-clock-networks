import ModularTime.HeatResponse

/-! An interval information bound for arbitrary finite amplitude
orbits. Nothing here assumes the date average is stationary. -/
namespace ModularTime.Heat
open Real Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
open SignalInfo SignalRead Matrix PathClock Mixed

def represents (a t : ℝ) (f : ℝ → ℂ) (c : ℂ) : Prop :=
  Integrable (flow a t f) ∧ (∫ x, flow a t f x) = (mass a:ℂ) * c
variable {a t : ℝ}

theorem weighted {I : Type} [Fintype I] {F : I → ℝ → ℂ} {C : I → ℂ}
    (h : ∀ i, represents a t (F i) (C i)) (b : I → ℂ) :
    represents a t (fun x => ∑ i, b i * F i x) (∑ i, b i * C i) := by
  have g : flow a t (fun x => ∑ i, b i * F i x) = fun x => ∑ i, b i * flow a t (F i) x := by
    funext x
    simp only [flow,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have m (i) (_ : i ∈ univ) := (h i).1.const_mul (b i)
  unfold represents
  rw [g]
  refine ⟨integrable_finset_sum _ m,?_⟩
  rw [integral_finset_sum _ m,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul,(h i).2,mul_left_comm]

theorem exp_shift (x : ℝ) (z : ℂ) : atom x (z-1)* (exp x:ℂ) = atom x z := by
  rw [atom,atom,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  ring

namespace Signal
variable {N T : Type} [Fintype N] [DecidableEq N] [Fintype T] (S : Signal T N)

theorem component (ha : 0 < a) (r : T) (z : ℂ) (i : Index N) :
    represents a (S.t r) (fun x => S.auxiliary a z x i) (S.damp a r z i) := by
  let c := S.A i * atom (-tax a (S.E i)) (z-1)
  have e : flow a (S.t r) (fun x => S.auxiliary a z x i) =
      fun x => c * ((G a (x-S.t r):ℂ) * PathClock.wave (S.E i*x)) :=
    funext fun _ => mul_left_comm _ _ _
  unfold represents
  rw [e]
  refine ⟨(wave_integrable ha _ _).const_mul c,?_⟩
  rw [integral_const_mul,fourier ha,damp,W,twist]
  unfold c
  linear_combination (S.A i * (mass a:ℂ) * PathClock.wave (S.E i*S.t r)) *
    exp_shift (-tax a (S.E i)) z

theorem superpose (ha : 0 < a) (r : T) (z : ℂ) :
    represents a (S.t r) (fun x => S.load r z (S.auxiliary a z x)) (S.load r z (S.damp a r z)) :=
  Heat.weighted (fun j => Heat.weighted (S.component ha r z) (S.B r j))
    (fun j => conj (vec (S.F r) j) * atom (S.fee j) z)

theorem right (ha : 0 < a) (z : ℂ) (hz : z.re = 1) :
    ‖∑ p, S.integralCoeff p * atom (S.integralRate a p) z‖ ≤ exp (log (volumeFactor a)/2) := by
  rw [S.expand]
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq (exp _),← exp_add,add_halves,exp_log (factor_pos ha)]
  refine control (Q := fun r x => S.load r z (S.auxiliary a z x))
    ha S.times S.prob S.total (S.response a hz) (fun i => (S.superpose ha i z).1) ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [(S.superpose ha i z).2,mul_left_comm]

theorem information (ha : 0 < a) :
    Mixed.entropy S.p - Mixed.entropy S.s ≤ 2 * S.charge a + log (1+√(a/(2*π))) := by
  have e := Mixed.exponential S.integralCoeff (S.integralRate a) (log (volumeFactor a)/2)
    S.identity (S.left a) (S.right ha)
  rw [S.derivative,factor ha] at e
  linarith only [e]

end Signal
end
end ModularTime.Heat
