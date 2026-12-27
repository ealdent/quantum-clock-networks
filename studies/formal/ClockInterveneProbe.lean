import Formal.ClockInterveneClockSize

/-! A finite version of the dimension test. Four binary tests suffice.
The comparison uses *joint* probabilities, not ratios from rare events.
The probes require calibrated access to the device energy coherences. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Complex Finset
open scoped ComplexConjugate

def probe (n : Level) (b : Bool) := band false false 0 + sign b • band false false n

/-- A ket of squared length at most one gives a valid rank-one effect. -/
theorem probe_size (n : Level) (h : n ≠ 0) (b : Bool) :
    StillGround.mass (probe n b) ≤ 1 := by
  have e : probe n b = encode (fun a u => part 0 a u + sign b * part n a u) := by
    change encode (part 0) + sign b • encode (part n) = _
    funext x
    simp only [encode,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e,encoded_norm]
  fin_cases n
  · contradiction
  all_goals
    cases b <;> norm_num [size,part,sign,map_div₀,map_ofNat,normSq_ofNat]

def agrees (ρ : Kernel) := ∀ x y, conj (ρ x y) = ρ y x
def probeRate (ρ : Kernel) (n : Level) (b : Bool) :=
  (born ρ (dm (probe n b))).re

theorem contrast_read (ρ : Kernel) (h : agrees ρ) (n : Level) :
    probeRate ρ n false - probeRate ρ n true = 4 * (inner (marker n) ρ).re := by
  have t : born ρ (dm (probe n false)) - born ρ (dm (probe n true)) =
      2 * (inner (marker n) ρ + conj (inner (marker n) ρ)) := by
    simp only [inner,map_sum]
    conv_rhs =>
      arg 2
      rhs
      rw [sum_comm]
    simp only [born,← sum_sub_distrib,← sum_add_distrib,Finset.mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [dm,probe,marker,history,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_mul,
      map_add,map_one,map_neg,starRingEnd_self_apply,h y x,show sign false = 1 by rfl,
      show sign true = -1 by rfl]
    ring
  unfold probeRate
  rw [← sub_re,t]
  simp [mul_re]
  ring

def firstSlot : Hour := (false,false)
def jointReady := conditional (history false false) (timeEvent (tick 0) firstSlot)

theorem quarter_ready : jointReady = (1/4 : ℂ) • dm (encode ready) := by
  rw [jointReady,conditional_slice,read_time,show offset firstSlot = 0 by simp [offset,firstSlot],
    add_zero,timed_start]
  funext x y
  change dm ((1/2 : ℂ) • encode ready) x y = (1/4 : ℂ) * dm (encode ready) x y
  simp only [dm,Pi.smul_apply,smul_eq_mul,map_mul,map_div₀,map_ofNat,map_one]
  ring

theorem clock_witness :
    (Fintype.card Level = 3) ∧ Whole clockEnergy (history false false) ∧
    conditional (history false false) (timeEvent (tick 0) firstSlot) =
      (1/4 : ℂ) • dm (encode ready) :=
  ⟨by decide,history_stationary _ _,quarter_ready⟩

theorem visible_contrast (n : Level) :
    probeRate jointReady n false - probeRate jointReady n true =
      if n = 1 then 1/8 else 1/16 := by
  have e : agrees jointReady := by
    rw [quarter_ready]
    intro x y
    simp only [dm,Pi.smul_apply,smul_eq_mul,map_mul,map_div₀,map_ofNat,map_one,
      starRingEnd_self_apply]
    ring
  rw [contrast_read _ e]
  have r : inner (marker n) jointReady = 1/4 * inner (marker n) (dm (encode ready)) := by
    rw [quarter_ready]
    simp only [inner,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [r,marker_value]
  split <;> norm_num

/-- A smaller clock misses some joint event by at least 1/32. It need
not match the probability assigned to the clock outcome itself. -/
theorem small_clock_error {Y : Type} [Fintype Y] {E : Y → ℝ} {ρ : Y → Y → Kernel}
    (s : Whole E ρ) (small : Fintype.card Y ≤ 2) (R : Sector.Table Y)
    (herm : agrees (conditional ρ R)) (ε : ℝ)
    (h : ∀ n : Level, n ≠ 0 → ∀ b : Bool,
      |probeRate (conditional ρ R) n b - probeRate jointReady n b| ≤ ε) :
    1/32 ≤ ε := by
  by_contra! a
  have reach (n : Level) (hn : n ≠ 0) : ∃ k l, E k - E l = n.val := by
    apply required_gap s R
    intro eq
    have d := contrast_read _ herm n
    rw [eq,zero_re,mul_zero] at d
    have w := visible_contrast n
    split at w <;> linarith [(abs_le.mp (h n hn false)).1, (abs_le.mp (h n hn true)).2]
  have k := three_levels (E := E) (by simpa using reach 1 (by decide))
    (by simpa using reach 2 (by decide))
  omega

end ClockNetwork.Intervene.Relay
