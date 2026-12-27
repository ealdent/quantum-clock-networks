import Formal.ClockResidentParity

/-! An unconditional test for a disjoint simultaneous record. No
measurement of the other record is needed for the single-cell score.
It suffices that such a record could be read. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Parity
open Finset
variable {n : ℕ} {R : Type} [Fintype R]
variable (s : Port n) (F : R → V n) (B : R → Mask n)

def mass := ∑ r, Law.mass (F r)
def plus := ∑ r, Law.mass (s.plus (F r))
def sector (t : Bool) := ∑ r, Law.mass (cut (B r) t (F r))

/-- Credit every mask one flag away. Incorrect marks, illegal masks
and mistaken identifications of the source are not penalized. -/
def neighbours :=
  ∑ r, ∑ w, if Cell.One w.1 (B r) then Complex.normSq (F r w) else 0

theorem partition : sector F B true + sector F B false = mass F := by
  simp only [mass,sector,← sum_add_distrib,split]

theorem included : neighbours F B ≤ sector F B true := by
  refine sum_le_sum fun r _ => sum_le_sum fun z _ => ?_
  by_cases h : Cell.One z.1 (B r)
  · simp [h,cut,needed _ _ h]
  · rw [if_neg h]
    exact Complex.normSq_nonneg _

theorem mean :
    2 * plus s F - mass F = ∑ r, (Law.inner (F r) (s.O (F r))).re := by
  rw [plus,mass,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [Port.born]
  ring

theorem circle :
    (2*plus s F - mass F)^2 + (2*sector F B true - mass F)^2 ≤ (mass F)^2 := by
  rw [mean,← partition F B,show 2*sector F B true - (sector F B true + sector F B false) =
      sector F B true - sector F B false by ring]
  apply Trace.disc
  intro x y
  simp only [sector,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun r _ => estimate s (B r) (F r) x y

theorem approximate (h : mass F / 2 ≤ neighbours F B) :
    (2*plus s F - mass F)^2 + (2*neighbours F B - mass F)^2 ≤ (mass F)^2 := by
  have k := included F B
  have t := circle s F B
  nlinarith [mul_nonneg (show 0 ≤ sector F B true - neighbours F B by linarith)
    (show 0 ≤ sector F B true + neighbours F B - mass F by linarith)]

theorem certain (h : neighbours F B = mass F) :
    plus s F = mass F / 2 := by
  have m : 0 ≤ mass F := sum_nonneg fun _ _ => Law.positive_mass _
  have t := approximate s F B (by linarith)
  rw [h] at t
  nlinarith

theorem one_site (i : Fin n) (h : neighbours F B = mass F) (hF : 0 < mass F) :
    plus (Axes.fixed i) F / mass F = 1/2 := by
  rw [certain _ F B h]
  field_simp

theorem imperfect (hF : mass F = 1) (e : ℝ) (he : e ≤ 1/2)
    (h : 1-e ≤ neighbours F B) : (plus s F - 1/2)^2 ≤ e*(1-e) := by
  have t := approximate s F B (by linarith)
  rw [hF] at t
  nlinarith [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ neighbours F B - e by linarith)]

end ClockNetwork.Resident.Ring.Parity
