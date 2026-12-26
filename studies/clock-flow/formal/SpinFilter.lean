import ClockFlow.SpinPorts
import ClockFlow.MixedModes

/-! The real state filter acts by the required angles, even on
blocks where a sign flip is necessary to keep the square root positive. -/
noncomputable section
namespace ClockFlow.Spin
open Real Arrow FiniteSignal Gallery Finset
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] {N j k : ℕ}

theorem phase (t : ι → ℝ) (v : Space ι) (i : ι) :
    (polar t).phase v i = cis (right (t i)) * v i := by
  let u := right (t i)
  change (cos u:ℂ)*v i - (-(sin u:ℂ)*Complex.I)*v i = cis u * v i
  rw [← sub_mul]
  congr 1
  apply Complex.ext <;> simp [cosine,sine,Complex.mul_re,Complex.mul_im]
  · rw [← Complex.ofReal_cos,Complex.ofReal_re]
  rw [← Complex.ofReal_sin,Complex.ofReal_re]

theorem action (t : ι → ℝ) (v : Space ι) (i : ι) :
    step (polar t).U v i = cis (2*t i) * v i := by
  change -((polar t).U v i) = _
  rw [Polar.operator,PiLp.neg_apply,neg_neg,phase,phase,← mul_assoc,twice]

theorem tuned_norm (t : ι → ℝ) (v : Space ι) (i : ι) :
    ‖(polar t).tune v i‖ = ‖v i‖ := by
  rw [Polar.tune,Polar.operator,PiLp.neg_apply,norm_neg,phase,phase,phase]
  simp only [norm_mul,unit,one_mul]

theorem power (t : ι → ℝ) (v : Space ι) (i : ι) (k : ℕ) :
    tick (step (polar t).U) k v i = cis (2*k*t i) * v i := by
  induction k with
  | zero => simp [cis]
  | succ k ih =>
    rw [Nat.cast_succ,add_comm (k:ℤ),join,tick,zpow_one,action,ih,Nat.cast_succ,
      show 2*((k:ℝ)+1)*t i=2*t i+2*k*t i by ring,add,mul_assoc (cis _)]

def turns (N : ℕ) (i : Fin (N+1)) := θ N i
def sector (N : ℕ) := polar (turns N)
def offset (N j : ℕ) := (N+2:ℝ)*(θ N j - β N j)

def port (N : ℕ) (r : ℕ → ℝ) : Space (Fin (N+1)) :=
  WithLp.toLp 2 fun i => (√(mass N i):ℂ) * cis (r i)

theorem normalized (N : ℕ) (r : ℕ → ℝ) : ‖port N r‖ = 1 := by
  have e : inner ℝ (port N r) (port N r) = 1 := by
    rw [PiLp.inner_apply,← total N,← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    unfold port
    simp only [PiLp.toLp_apply,dot,sub_self,cos_zero,mul_one,
      sq_sqrt (mass_pos (Nat.le_of_lt_succ i.isLt)).le]
  rw [real_inner_self_eq_norm_sq] at e
  nlinarith [norm_nonneg (port N r)]

def measured (N j k : ℕ) :=
  mass N j * cos (offset N j - 2*k*θ N j)

theorem advance (N k : ℕ) :
    inner ℝ (port N (offset N)) (tick (step (sector N).U) k (port N 0)) =
      ∑ j ∈ range (N+1), measured N j k := by
  rw [PiLp.inner_apply,← Fin.sum_univ_eq_sum_range (fun j => measured N j k)]
  apply sum_congr rfl
  intro i _
  rw [sector,power]
  have q : cis 0 = 1 := by simp [cis]
  simp only [port,PiLp.toLp_apply,Pi.zero_apply,q,mul_one]
  rw [mul_comm (cis _),dot,sq_sqrt (mass_pos (Nat.le_of_lt_succ i.isLt)).le]
  rfl

theorem difference (N k : ℕ) :
    delta (step (sector N).U) (port N 0) (port N (offset N)) k =
    ∑ j ∈ range (N+1), (measured N j k - measured N j (k+1)) := by
  let V := step (sector N).U
  have d : tick V k (port N 0 - V (port N 0)) =
      tick V k (port N 0) - tick V (↑(k+1:ℕ)) (port N 0) := by
    rw [Nat.cast_succ,join,tick,map_sub,tick,tick,tick,zpow_one]
  rw [delta,d,inner_sub_right,advance,advance,sum_sub_distrib]

end ClockFlow.Spin
