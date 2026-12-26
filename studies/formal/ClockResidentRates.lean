import Formal.ClockResidentContrast
import Mathlib.Tactic.FieldSimp

/-! Unconditional Born probabilities for three candidates, with the
same register sizes, ports and score. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround Finset ComplexConjugate

variable {m : ℕ} [NeZero m]

def rate (f : Point (2*m) → ℂ) : ℝ :=
  Law.mass (ports.plus f) / Law.mass f

theorem born_rate (f : Point (2*m) → ℂ) (h : Law.mass f ≠ 0) :
    rate f = (1 + signal f / Law.mass f)/2 := by
  rw [rate,Port.born,signal]
  field_simp

theorem constant_amp (A : RecordRule (2*m)) (e : Edge m) (u : Input m) (t : Bool) :
    amp A (ray A 1) e u t = 1 :=
  if_pos ((listed A _).mpr ⟨(endAt e t,u),rfl⟩)

theorem equal_weight (A : RecordRule (2*m)) :
    Law.mass (ray A 1) = (4*m:ℝ) * Fintype.card (Input m) := by
  rw [total (on_support A 1)]
  simp [weight,constant_amp,Edge]
  ring

theorem copies (m : ℕ) : 0 < (Fintype.card (Input m) : ℝ) := by
  exact_mod_cast Fintype.card_pos

theorem positive_weight (A : RecordRule (2*m)) : 0 < Law.mass (ray A 1) := by
  rw [equal_weight]
  have hm : 0 < m := NeZero.pos _
  exact mul_pos (by positivity) (copies m)

theorem equal_signal (A : RecordRule (2*m)) (ha : Dark A) :
    signal (ray A 1) = q * 2 * ∑ e : Edge m, overlap A e.1 (site e.2) := by
  rw [measured (at_sites ha) (on_support A 1),mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  rw [overlap,mul_sum]
  apply sum_congr rfl
  intro u _
  simp [constant_amp,cross,aligned]

theorem honest_rate :
    rate (ray (plain (n := 2*m)) 1) = (1+q)/2 := by
  rw [born_rate _ (positive_weight _).ne',equal_signal _ plain_dark,totals.1,equal_weight]
  have h := (copies m).ne'
  have h' : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  change (1 + q*2*(2*m*(Fintype.card (Input m):ℝ))/(4*m*Fintype.card (Input m)))/2 = _
  field_simp
  ring

theorem rival_rate :
    rate (ray (rival (n := 2*m)) 1) = (1 + q * (2*m + 1) / (4*m))/2 := by
  rw [born_rate _ (positive_weight _).ne',equal_signal _ (wired_dark _),
      mul_assoc,totals.2,equal_weight]
  have h := (copies m).ne'
  have h' : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  change (1 + q*((2*m+1)*(Fintype.card (Input m):ℝ))/(4*m*Fintype.card (Input m)))/2 = _
  field_simp

def basis {n : ℕ} (z w : Point n) : ℂ := if w = z then 1 else 0

theorem archive_rate (z : Point (2*m)) : rate (basis z) = 1/2 := by
  have hs : signal (basis z) = 0 := by
    have h : ports.O (basis z) z = 0 := basis_zero _ _
    rw [signal,Law.inner, sum_eq_single z]
    · rw [h]; simp
    · intro y _ hy
      simp [basis,hy]
    · simp
  have hm : Law.mass (basis z) ≠ 0 := by
    rw [Ne,Law.zero_mass]
    exact fun h => by simpa [basis] using congrFun h z
  rw [born_rate _ hm,hs]
  simp

theorem controls :
    1/2 < rate (ray (rival (n := 2*m)) 1) ∧
    rate (ray (rival (n := 2*m)) 1) < rate (ray (plain (n := 2*m)) 1) := by
  rw [honest_rate,rival_rate]
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast NeZero.pos m
  have hm : (0:ℝ) < m := by linarith
  have hq := q_pos
  constructor
  · have t : 0 < q * (2*m+1)/(4*m) := by positivity
    linarith
  · have t : q * (2*m+1)/(4*m) < q := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith

theorem six :
    let a := rate (ray (plain (n := 2*3)) 1)
    let b := rate (ray (rival (n := 2*3)) 1)
    0.85355 < a ∧ a < 0.85356 ∧ 0.70623 < b ∧ b < 0.70624 := by
  dsimp only
  rw [honest_rate,rival_rate]
  have v : 0.707106 < q ∧ q < 0.707107 := by constructor <;> nlinarith [q_pos,q_sq]
  norm_num
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

end ClockNetwork.Resident.Ring
