import Formal.ClockInterveneMasks
import Formal.ClockInterveneClassify

/-! A test of independent losses and a sharp error threshold for a
fully reversed first interrogation, using the second agreements only. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex

def independentMarks (w : Sheet) :=
  w low = (w low + w up) * (w low + w down)

def centred (p : Sheet) (x : Pair) := p x - 1/2

/-- Binary independence is equivalent to factorization of the chance
that neither site retained a mark. This tests it directly in the data. -/
theorem separate_marks {ρ : Table Box} (s : State ρ) {w : Sheet} (d : MaskLaw w)
    (f : Pair → Pair) (k : rates ρ false false ≠ 1/2) :
    independentMarks w ↔
      centred (readings ρ w f) low * centred (readings ρ w f) high =
      centred (readings ρ w f) down * centred (readings ρ w f) up := by
  rw [masks_formula s d]
  simp only [centred,low,up,down,signalLeft,add_sub_cancel_left]
  have a := sub_ne_zero.mpr k
  rw [mul_mul_mul_comm (rates ρ false false - 1/2) _ (rates ρ false false - 1/2),
    ← mul_assoc,mul_right_inj' (mul_ne_zero a a)]
  rfl

theorem constant_floor {w : Sheet} {c ε : ℝ}
    (fit : ∀ x, |signalLeft (3/4) w x - c| ≤ ε) : (1-w low)/8 ≤ ε := by
  have a := (abs_le.mp (fit low)).2
  have b := (abs_le.mp (fit high)).1
  simp only [low,signalLeft] at a b
  linarith

theorem middle_fit {w : Sheet} (d : MaskLaw w) (x : Pair) :
    |signalLeft (3/4) w x - (1/2 + (1+w low)/8)| ≤ (1-w low)/8 := by
  have n := d.norm
  have l := d.pos low
  have u := d.pos up
  have a := d.pos down
  have t := d.pos high
  unfold low up down high at *
  rcases x with ⟨i,j⟩
  cases i <;> cases j <;> simp only [signalLeft,low,up,down] <;> apply abs_le.mpr <;>
    constructor <;> linarith

theorem no_info {ρ : Table Box} (s : State ρ) (x f : Pair) :
    echoRate ρ x low low f = rates ρ false false := by
  simp [echo_law s,breaks,low]

/-- Even an uncalibrated *constant* explanation cannot improve on the
best stationary product source with complete reversal. This concerns
only the four final agreement rates, not the first answers. -/
theorem reversal_price {w : Sheet} (d : MaskLaw w) (f : Pair → Pair) {ε : ℝ} :
    (∃ σ, State σ ∧ Independent σ ∧ Invariant whole σ ∧
      ∀ x, |readings target w f x - echoRate σ x low low (f x)| ≤ ε) ↔
      (1-w low)/8 ≤ ε := by
  rw [(target_return d f).1]
  constructor
  · rintro ⟨σ,s,-,-,fit⟩
    simp only [no_info s] at fit
    exact constant_floor fit
  intro h
  let r := (1+w low)/8
  have lim : ‖(r:ℂ)‖ ≤ 1/4 := by
    have k : 0 ≤ r := by unfold r; linarith [d.pos low]
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg k]
    unfold r
    linarith [d.norm,d.pos up,d.pos down,d.pos high]
  have bound : disk (sumPart (prediction 0 r)) (diffPart (prediction 0 r)) :=
    by rw [(decode 0 r).1,(decode 0 r).2]; exact ⟨rfl,lim⟩
  obtain ⟨σ,s,a,b,e⟩ := (stationary_iff _).mpr bound
  refine ⟨σ,s,a,b,fun x => ?_⟩
  rw [no_info s,e,prediction,zero_re,add_zero,ofReal_re]
  exact (middle_fit d x).trans h

end ClockNetwork.Intervene.PairTest
