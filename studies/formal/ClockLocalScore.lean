import Formal.ClockLocalPorts
import Formal.ClockLocalEdit

/-! Terminal predictions without sorting by either local coin.
The two settings of Charlie are r Z ± s X. The axes here are chosen to
maximize the smaller of the margins on opposite sides of the order bound. -/
noncomputable section
namespace ClockNetwork.LocalScore
open OrderEcho OrderLink LocalPorts OrderBound OrderModel LocalEdit

def lottery (p : ℝ) (P Q : Law) : Law :=
  fun i j y z b c f => mix p (P i j y z b c f) (Q i j y z b c f)

theorem affine (p u v r s : ℝ) :
    lottery p (probability u r s) (probability v r s) = probability (mix p u v) r s := by
  funext i j y z b c f
  simp only [lottery, probability, mix, true_and, if_true, Bool.false_eq_true, if_false,
    Bool.true_eq_false]
  split_ifs <;> ring

/-- Both local coins are stored on distinct orthogonal wires. Tracing them
gives four branches. p is the mass of q = 1. -/
def data (p r s : ℝ) : Law :=
  let pair := fun q => lottery (1/2) (probability (coherent q false) r s)
    (probability (coherent q true) r s)
  lottery p (pair true) (pair false)

theorem table (p r s : ℝ) : data p r s = probability ((1+p)/2) r s := by
  dsimp only [data]
  rw [affine, affine, affine]
  congr 1
  norm_num [mix, coherent, output_law]
  ring

/-- The score and an event involving only the two external detectors. -/
def total (p r s : ℝ) := OrderBound.score (fromLaw (data p r s))

theorem prediction (p r s : ℝ) : total p r s = 3/2 + (r+(1+p)/2*s)/4 := by
  rw [total, table]
  exact (score_eq ..).trans (OrderEcho.prediction ..)

theorem unit_axes : (7/25:ℝ)^2+(24/25:ℝ)^2=1 := by norm_num

theorem response (p : ℝ) :
    total p (7/25) (24/25) = 169/100 + 3*p/25 ∧
    agreement ((1+p)/2) = 37/50 + 6*p/25 := by
  rw [prediction, LocalEdit.law]
  constructor <;> ring

theorem straddle {p : ℝ} (lo : 0 ≤ p) :
    DefiniteOrder (fromLaw (data p (7/25) (24/25))) ↔ p ≤ 1/2 := by
  rw [table]
  change DefiniteOrder (game ((1+p)/2) (7/25) (24/25)) ↔ _
  rw [threshold (by norm_num) (by positivity)]
  constructor <;> intro h <;> linarith

theorem local_toggle (a : ℂ) (h : ‖a‖^2=1/2) :
    total (weight a a true) (7/25) (24/25) = 169/100 ∧
    total (weight a (-a) true) (7/25) (24/25) = 181/100 ∧
    total (weight 1 0 true) (7/25) (24/25) = 7/4 := by
  obtain ⟨h₁,h₂,_⟩ := local_phase a h
  rw [h₁, h₂, fair, (response _).1, (response _).1, (response _).1]
  norm_num

def margin (r s : ℝ) :=
  min (7/4 - total 0 r s) (total 1 r s - 7/4)

/-- Sharp maximin choice, with unique oriented axes even when either
coefficient is allowed to be negative. -/
theorem optimal {r s : ℝ} (hu : r^2+s^2=1) :
    margin r s ≤ 3/50 ∧ (margin r s = 3/50 ↔ r = 7/25 ∧ s = 24/25) := by
  have force : 3/50 ≤ margin r s → r = 7/25 ∧ s = 24/25 := by
    rw [margin, le_min_iff, prediction, prediction]
    rintro ⟨h₁,h₂⟩
    have tangent : 7*r+24*s ≤ 25 := by
      nlinarith [sq_nonneg (25*r-7), sq_nonneg (25*s-24)]
    constructor <;> linarith
  have attain : margin (7/25) (24/25) = 3/50 := by norm_num [margin, prediction]
  constructor
  · by_contra! h
    obtain ⟨rfl,rfl⟩ := force h.le
    exact h.ne' attain
  · refine ⟨fun h => force h.ge, ?_⟩
    rintro ⟨rfl,rfl⟩
    exact attain

/-- At any inspection, even arbitrary unfinished reports of weight at
most 1/32 cannot spoil the strict separation. Each score lies in [0,2]. -/
theorem early {e : ℝ} (lo : 0 ≤ e) (hi : e ≤ 1/32)
    {a b : ℝ} (ha : a ≤ 2) (hb : 0 ≤ b) :
    mix e a (total 0 (7/25) (24/25)) < 7/4 ∧
    7/4 < mix e b (total 1 (7/25) (24/25)) := by
  rw [(response _).1, (response _).1]
  unfold mix
  constructor <;> nlinarith

/-- v is the overlap of an additional inaccessible tag at the write.
Only q = k = true needs this factor. If k is false the tags coincide,
and if q is false with k true the visible witness is already orthogonal. -/
def withTag (p v r s : ℝ) : Law :=
  lottery p (lottery (1/2) (probability 1 r s) (probability v r s))
    (lottery (1/2) (probability 1 r s) (probability 0 r s))

theorem tagged_table (p v r s : ℝ) : withTag p v r s = data (p*v) r s := by
  rw [withTag, table, affine, affine, affine]
  congr 1
  unfold mix
  ring

theorem irreversible (p r s : ℝ) : withTag p 0 r s = data 0 r s := by
  rw [tagged_table, mul_zero]

theorem individual (v r s : ℝ) (y z b : Bool) :
    let h := (game v r s).h y z
    h b false + h b true = 1/2 ∧ h false b + h true b = 1/2 := by
  simp only [h_law, sign, Bool.false_eq_true, if_true, if_false]
  constructor <;> ring

/-- One fixed preparation. The resident coin starts at zero, so its two
alternatives have equal mass. The remote agreement event is a win exactly
when q is true. The extra tag overlap u is 1 in the reversible model. -/
def wins (u : ℝ) :=
  weight 1 0 false * (1 - agreement (1/2)) +
    weight 1 0 true * agreement ((1+u)/2)

theorem internal_test (u : ℝ) : wins u = 1/2 + 3*u/25 := by
  rw [wins, fair, fair, LocalEdit.law, LocalEdit.law]
  ring

theorem contrast_all : wins 1 = 31/50 ∧ wins 0 = 1/2 := by
  norm_num [internal_test]

/-- A fair-looking archive can nevertheless agree with the predictions.
Cells (q=0,unequal), (0,equal), (1,unequal), (1,equal), out of 100.
An independent fair bit can choose which detector returns zero. -/
theorem archived :
    (13+37:ℝ)/100 = 1/2 ∧ (1+49:ℝ)/100 = 1/2 ∧
    (37:ℝ)/100 = weight 1 0 false * agreement (1/2) ∧
    (49:ℝ)/100 = weight 1 0 true * agreement 1 ∧
    (13+49:ℝ)/100 = wins 1 := by
  norm_num [fair, LocalEdit.law, internal_test]

end ClockNetwork.LocalScore
