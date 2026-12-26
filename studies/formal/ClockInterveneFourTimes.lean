import Formal.ClockInterveneHistory

/-! Four outcomes on a three-level clock. The phase origin is free.
Each outcome gives a normalized time slice with weight one quarter.
The clock read is an extra physical assumption, not a stable record. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Complex Finset
open scoped ComplexConjugate Real

abbrev Hour := Bool × Bool

def step (c : Hour) := sign c.1 * (if c.2 then -I else 1)
def offset (c : Hour) : ℝ := (if c.1 then π else 0) + (if c.2 then π/2 else 0)
def row (z : ℂ) (c : Hour) (n : Level) := (z * step c)^n.val / 2
def timeEvent (z : ℂ) (c : Hour) : Sector.Table Level := fun n m => conj (row z c n) * row z c m

theorem tick_add (t u : ℝ) : tick (t+u) = tick t * tick u := by
  simp only [tick,← exp_add]
  congr 1
  push_cast
  ring

theorem tick_offset (c : Hour) : tick (offset c) = step c := by
  have a : tick π = -1 := by rw [tick,exp_mul_I,← ofReal_cos,← ofReal_sin]; simp
  have b : tick (π/2) = -I := by rw [tick,exp_mul_I,← ofReal_cos,← ofReal_sin]; simp
  have d : tick 0 = 1 := by simp [tick]
  rcases c with ⟨u,v⟩
  cases u <;> cases v <;> simp [offset,step,sign,tick_add,a,b,d]

theorem fourth (n m : Level) :
    (∑ c : Hour, conj (step c ^ n.val) * step c ^ m.val) = if n = m then 4 else 0 := by
  fin_cases n <;> fin_cases m <;>
    norm_num [Fintype.sum_prod_type,step,sign,Complex.I_sq,
      show (2:Level) ≠ 1 by decide,show (2:Level) ≠ 0 by decide,
      show (1:Level) ≠ 2 by decide,show (0:Level) ≠ 2 by decide] <;> ring_nf <;>
    norm_num [I_sq,show I^3 = -I by rw [pow_succ,I_sq]; ring]

/-- Completeness of the four rank-one effects on the reference clock. -/
theorem complete_time {z : ℂ} (h : normSq z = 1) (n m : Level) :
    (∑ c, timeEvent z c n m) = if n = m then 1 else 0 := by
  have e : (∑ c, timeEvent z c n m) =
      (conj z ^ n.val * z ^ m.val)/4 *
      ∑ c : Hour, conj (step c ^ n.val) * step c ^ m.val := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun c _ => ?_
    simp only [timeEvent,row,mul_pow,map_div₀,map_ofNat,map_mul,map_pow]
    ring
  rw [e,fourth]
  split
  · next s =>
      subst m
      rw [← mul_pow,mul_comm (conj z),Complex.mul_conj,h,ofReal_one,one_pow]
      norm_num
  · rw [mul_zero]

def slice (i j : Bool) (t : ℝ) (c : Hour) : Vector :=
  fun x => ∑ n, row (tick t) c n * band i j n x

/-- Amplitude equality, including the probability of this reading. -/
theorem read_time (i j : Bool) (t : ℝ) (c : Hour) :
    slice i j t c = (1/2 : ℂ) • timed i j (t + offset c) := by
  funext x
  simp only [slice,timed,tick_add,tick_offset,row,Pi.smul_apply,smul_eq_mul,
    ← phase_sum,Finset.mul_sum]
  exact sum_congr rfl fun n _ => by ring

theorem every_time (i j : Bool) (t : ℝ) (c : Hour) :
    StillGround.mass (slice i j t c) = 1/4 := by
  rw [read_time,scale_mass,timed,trial_size (phase_size _ (tick_on_circle _)),
    map_div₀,half_div,map_one,mul_one]

theorem moving_event (t : ℝ) (c : Hour) :
    ¬ Sector.Invariant clockEnergy (timeEvent (tick t) c) := by
  intro h
  have a := h 0 1 (by norm_num [clockEnergy])
  have b : tick t ≠ 0 := by
    intro e
    have s := tick_on_circle t
    rw [e,map_zero] at s
    norm_num at s
  have s : step c ≠ 0 := by
    rcases c with ⟨v,w⟩
    cases v <;> cases w <;> simp [step,sign]
  norm_num [timeEvent,row,b,s,map_ofNat] at a

end ClockNetwork.Intervene.Relay
