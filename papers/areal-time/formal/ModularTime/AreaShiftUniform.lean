import ModularTime.AreaShiftActive

/-! Uniform error of the optimized threshold, including the inactive range and
both endpoints. Only the matrix approximation and a Lipschitz bound enter. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {D F : ℝ → ℝ} {R h δ b : ℝ}

theorem Approx.margin_nonneg (a : Approx D F R h δ) : 0 ≤ margin R h δ := by
  have := a.radius
  have := a.error
  unfold margin
  positivity

def predicted (F : ℝ → ℝ) (R b : ℝ) := max 0 (F (min (b/R) 1)-b)

theorem Approx.inactive_small (a : Approx D F R h δ) (hb : D 1 ≤ b) :
    predicted F R b ≤ margin R h δ := by
  have hr := a.radius
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have h2 : 0 < b := a.pos.trans_le hb
  have hl : D 1/R ≤ min (b/R) 1 :=
    le_min (by gcongr) ((div_le_one hr).mpr a.cap)
  have hx : min (b/R) 1 ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos a.pos hr).le.trans hl,min_le_right _ _⟩
  have hw : |min (b/R) 1-1| ≤ h/R := by
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
    have hq : 1 - D 1/R ≤ h/R := by
      field_simp
      linarith only [(abs_le.mp (a.near _ h1)).1]
    linarith only [hq,hl]
  have hf := (abs_le.mp (a.lip _ hx 1 h1)).2.trans (mul_le_mul_of_nonneg_left hw a.size)
  have hg := (abs_le.mp (a.precision _ h1)).1
  apply max_le a.margin_nonneg
  rw [margin,show 3*h^2/R=h*(h/R)+2*h^2/R by ring]
  linarith only [hf,hg,hb,show 0 ≤ 2*h^2/R by positivity]

theorem Approx.uniform (a : Approx D F R h δ) (hb : 0 ≤ b) :
    |value D b-predicted F R b| ≤ δ+3*h^2/R := by
  change |value D b-predicted F R b| ≤ margin R h δ
  rcases le_total b (D 1) with hd|hd
  · rw [predicted,min_eq_left ((div_le_one a.radius).mpr (hd.trans a.cap))]
    apply abs_le.mpr
    constructor
    · have hl : F (b/R)-b-margin R h δ ≤ value D b := by
        rcases hb.eq_or_lt with h0|h0
        · subst b; simpa using a.zero_lower
        exact a.active_lower h0 hd
      rw [neg_le_sub_iff_le_add]
      apply max_le
      · exact add_nonneg (a.nonneg hb) a.margin_nonneg
      linarith only [hl]
    linarith only [a.upper_value hb hd,le_max_right (0:ℝ) (F (b/R)-b)]
  have hp : 0 ≤ predicted F R b := le_max_left _ _
  rw [a.inactive hd,zero_sub,abs_neg,abs_of_nonneg hp]
  exact a.inactive_small hd

end ModularTime.Gowdy.HistoryReader.Shift
