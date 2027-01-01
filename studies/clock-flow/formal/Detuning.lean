import ClockFlow.StaticSamples
import ClockFlow.ContinuumCuts

/-! From an infinite list of detuned resolvent probes to a continuum
of mutually consistent, nonempty bins. The operator-domain input is
stated explicitly as a weak wave equation on the resolvent vectors. -/
noncomputable section
namespace ClockFlow.Waves
open Real Module Support Interval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s a b : ℝ}

structure Resolvent (C : Family E) (s : ℝ) (u v : E) where
  y : ℕ → E
  image : ℕ → E
  solve : ∀ n, image n + ((sample s n)^2-s^2) • y n = u
  deriv : ℕ → ℝ → ℝ
  initial : ∀ n, deriv n 0 = 0
  first : ∀ n x, HasDerivAt (fun t => inner ℝ (C.op t (y n)) v) (deriv n x) x
  second : ∀ n x, HasDerivAt (deriv n)
    (s^2*inner ℝ (C.op x (y n)) v-inner ℝ (C.op x (image n)) v) x
  bound : ∀ n, ∃ K : ℝ, 0 < K ∧ ∀ x, 0 ≤ x →
    |sample s n * inner ℝ (C.op x (y n)) v + deriv n x| ≤ K * exp (s*x)
  continuous : Continuous fun x => inner ℝ (C.op x u) v
  growth : ∃ K : ℝ, 0 < K ∧ ∀ x, 0 ≤ x → |inner ℝ (C.op x u) v| ≤ K * exp (s*x)

namespace Resolvent
variable {C : Family E} {u v : E} (R : Resolvent C s u v)

def decay := ∀ z ∈ Set.Ioo (exp (-1)) 1, ∃ A : ℝ, ∀ n : ℕ,
  |sample s n * inner ℝ (R.y n) v| ≤ A*z^n

theorem apart (d : R.decay) (x : ℝ) (e : |x| ≤ 1) : inner ℝ (C.op x u) v = 0 := by
  obtain ⟨K,p,k⟩ := R.growth
  have h : ∀ r ∈ Set.Icc (0:ℝ) 1, inner ℝ (C.op r u) v = 0 := by
    apply static_separation (fun n => sample s n * inner ℝ (R.y n) v) R.continuous p k _ d
    intro n
    obtain ⟨B,q,b⟩ := R.bound n
    refine ⟨fun t => sample s n*inner ℝ (C.op t (R.y n)) v + R.deriv n t,
      B,q,by simp [R.initial,C.zero],?_,b⟩
    apply smoothed _ (R.first n)
    intro t
    convert R.second n t using 1
    have eq := congrArg (fun x => inner ℝ (C.op t x) v) (R.solve n)
    simp only [map_add,map_smul,inner_add_left,real_inner_smul_left] at eq
    linarith
  have y := h |x| ⟨abs_nonneg _,e⟩
  rcases le_total 0 x with r|r
  · rwa [abs_of_nonneg r] at y
  rwa [abs_of_nonpos r,C.even] at y

def recover (d : R.decay) (w : E) (rate : 0 < s) (left : 0 < a) (right : 0 < b)
    (unit : ‖w‖ = 1) (ul : ‖u‖^2 = a) (vr : ‖v‖^2 = b)
    (uw : inner ℝ u w = a) (vw : inner ℝ v w = b)
    (base : ∀ x, C.op x w = cosh (s*x) • w)
    (safe : C.safe (u - a • w)) : Pair E s a b :=
  ⟨C,w,u,v,rate,left,right,unit,ul,vr,uw,vw,base,safe,R.apart d⟩

end Resolvent
end ClockFlow.Waves
