import Formal.ClockPassageFit

/-!
What two or three return probabilities identify about the strength p of an
unread copy. A common process K is required throughout. Error budgets are
deterministic and simultaneous. No sampling model is assumed.
-/

noncomputable section
namespace ClockNetwork.PassageFit
open ClockNetwork.Passage

variable {L : Type*} [Fintype L]

/-- Compatible data for both choices of reader and a fixed intervening
unitary. By `simulate`, allowing arbitrary valid compressions adds no points. -/
def Fits (g a p : ℝ) : Prop :=
  ∃ K : Family Unit, TP K ∧ ∀ c : Bool,
    returnWeight c 0 K = g ∧ returnWeight c p K = a

theorem fits_of_valid (K : Family L) (hv : Valid K) (c d : Bool)
    {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    Fits (returnWeight c 0 K) (returnWeight d p K) p := by
  rw [returnWeight_eq _ _ le_rfl zero_le_one, returnWeight_eq _ _ hp hu]
  have clear : observed 0 K = baseline K := by simp [observed]
  rw [clear, Fits, paired_region _ _ _ hp hu]
  obtain ⟨lo,hi⟩ := bounds K hv
  exact ⟨baseline_nonneg K, by linarith, observed_bounds K hv p hp⟩

/-- Above 1/4, intersect this exact interval with the physical range [0,1]. -/
theorem inference (g a p : ℝ) (hg : 1/4 < g) (hg' : g ≤ 1) (hp : 0 ≤ p) (hu : p ≤ 1) :
    Fits g a p ↔ 4*(g-a)/(3*g) ≤ p ∧ p ≤ (g-a)/(g-1/4) := by
  rw [Fits, paired_region _ _ _ hp hu, div_le_iff₀ (show 0 < 3*g by linarith),
    le_div_iff₀ (sub_pos.mpr hg)]
  unfold survival
  constructor
  · rintro ⟨_,_,lo,hi⟩
    constructor <;> linarith
  · rintro ⟨lo,hi⟩
    exact ⟨by linarith, hg', by linarith, by linarith⟩

/-- A single fixed unitary can hide every copy strength at once. -/
theorem blind (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/4) :
    ∃ K : Family Unit, TP K ∧ ∀ (c : Bool) (p : ℝ),
      0 ≤ p → p ≤ 1 → returnWeight c p K = g := by
  obtain ⟨K,hk,hb,hd⟩ := realize g g hg (by linarith) hu
  refine ⟨K,hk,?_⟩
  intro c p hp hp'
  rw [returnWeight_eq _ _ hp hp', observed, hb, hd]
  ring

/-- At high baseline, an unchanged score rules out every positive p. -/
theorem unchanged (g p : ℝ) (hg : 1/4 < g) (hg' : g ≤ 1) (hp : 0 ≤ p) (hu : p ≤ 1) :
    Fits g g p ↔ p = 0 := by
  rw [inference _ _ _ hg hg' hp hu]
  simp [hp, le_antisymm_iff]

/-- The two score errors enter with different coefficients. -/
theorem noisy_bounds {g a p G A ε : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (fit : Fits g a p)
    (hG : |G-g| ≤ ε) (hA : |A-a| ≤ ε) :
    p*(G-1/4) ≤ G-A+(2-p)*ε ∧ G-A-(2-3*p/4)*ε ≤ 3*p*G/4 := by
  obtain ⟨_,_,lo,hi⟩ := (paired_region _ _ _ hp hu).mp fit
  obtain ⟨g₁,g₂⟩ := abs_le.mp hG
  obtain ⟨a₁,a₂⟩ := abs_le.mp hA
  have hl := mul_le_mul_of_nonneg_left g₂ (survival_nonneg hu)
  have hh := mul_le_mul_of_nonneg_left g₁ (sub_nonneg.mpr hu)
  unfold survival at lo hl
  constructor <;> linarith

theorem noisy {g a p G A ε : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (fit : Fits g a p)
    (hG : |G-g| ≤ ε) (hA : |A-a| ≤ ε) :
    p*(G-1/4) ≤ G-A+2*ε ∧ G-A-2*ε ≤ 3*p*G/4 := by
  obtain ⟨lo,hi⟩ := noisy_bounds hp hu fit hG hA
  have h := mul_nonneg hp ((abs_nonneg _).trans hG)
  constructor <;> linarith

/-- Exact feasibility after clipping the baseline error interval to [0,1].
The observed data G and A may themselves be outside [0,1]. -/
theorem noisy_region (G A ε p : ℝ) (hε : 0 ≤ ε) (hp : 0 ≤ p) (hu : p ≤ 1) :
    (∃ g a, Fits g a p ∧ |G-g| ≤ ε ∧ |A-a| ≤ ε) ↔
    let low := max 0 (G-ε)
    let high := min 1 (G+ε)
    low ≤ high ∧ survival p * low ≤ A+ε ∧ A-ε ≤ (1-p)*high + p/4 := by
  let low := max 0 (G-ε)
  let high := min 1 (G+ε)
  have hl : 0 ≤ low := le_max_left _ _
  have hh : high ≤ 1 := min_le_left _ _
  have hq : 0 < survival p := by unfold survival; linarith
  have h₁ := sub_nonneg.mpr hu
  constructor
  · rintro ⟨g,a,hf,hG,hA⟩
    obtain ⟨hg,hg',lo,hi⟩ := (paired_region _ _ _ hp hu).mp hf
    obtain ⟨g₁,g₂⟩ := abs_le.mp hG
    obtain ⟨a₁,a₂⟩ := abs_le.mp hA
    have hlg : low ≤ g := max_le hg (by linarith)
    have hgh : g ≤ high := le_min hg' (by linarith)
    refine ⟨hlg.trans hgh, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left hlg hq.le).trans (lo.trans (by linarith))
    · exact (show A-ε ≤ a by linarith).trans
        (hi.trans (add_le_add_right (mul_le_mul_of_nonneg_left hgh h₁) _))
  · rintro ⟨hr,hlo,hhi⟩
    change low ≤ high at hr
    change survival p * low ≤ A+ε at hlo
    change A-ε ≤ (1-p)*high + p/4 at hhi
    let a := max (survival p * low) (A-ε)
    let g := min high (a / survival p)
    have ha : survival p * low ≤ a := le_max_left _ _
    have hlg : low ≤ g := le_min hr ((le_div_iff₀ hq).mpr (by linarith))
    have hgh : g ≤ high := min_le_left _ _
    have hg := hgh.trans hh
    refine ⟨g,a,(paired_region _ _ _ hp hu).mpr ⟨hl.trans hlg,hg,?_,?_⟩,?_,?_⟩
    · rw [mul_comm]
      exact (le_div_iff₀ hq).mp (min_le_right _ _)
    · rcases le_total high (a / survival p) with h | h
      · have hg' : g = high := min_eq_left h
        rw [hg']
        apply max_le _ hhi
        have hm := mul_le_mul_of_nonneg_left hr hq.le
        have slack := mul_nonneg hp (sub_nonneg.mpr hh)
        unfold survival at hm ⊢
        linarith
      · have eq : g * survival p = a := by
          rw [show g = a / survival p from min_eq_right h, div_mul_cancel₀ _ hq.ne']
        have slack := mul_nonneg hp (sub_nonneg.mpr hg)
        unfold survival at eq
        linarith
    · have left : G-ε ≤ low := le_max_right _ _
      have right : high ≤ G+ε := min_le_right _ _
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · have left : A-ε ≤ a := le_max_right _ _
      have right : a ≤ A+ε := max_le hlo (by linarith)
      exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Invert the exact noisy region when even the lowest plausible baseline
exceeds the blind threshold. Intersect the interval with [0,1]. -/
theorem noisy_inference (G A ε p : ℝ) (hε : 0 ≤ ε) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hg : 1/4 < G-ε) (hm : G-ε ≤ 1) :
    (∃ g a, Fits g a p ∧ |G-g| ≤ ε ∧ |A-a| ≤ ε) ↔
    let low := G-ε
    let high := min 1 (G+ε)
    4*(low-A-ε)/(3*low) ≤ p ∧ p ≤ (high-A+ε)/(high-1/4) := by
  have hh : G-ε ≤ min 1 (G+ε) := le_min hm (by linarith)
  rw [noisy_region _ _ _ _ hε hp hu]
  dsimp only
  rw [max_eq_right (show 0 ≤ G-ε by linarith), div_le_iff₀ (show 0 < 3*(G-ε) by linarith),
    le_div_iff₀ (sub_pos.mpr (hg.trans_le hh))]
  unfold survival
  constructor
  · rintro ⟨_,lo,hi⟩
    constructor <;> linarith
  · rintro ⟨lo,hi⟩
    exact ⟨hh,by linarith,by linarith⟩

/-- Pinching the grid register completely measures t. -/
theorem grid_pinched (K : Family L) :
    returnWeight false 1 K = dephased K := by
  rw [returnWeight_eq _ _ zero_le_one le_rfl]
  simp [observed]

/-- The grid calibration must retain the same K. -/
theorem calibration_line (K : Family L) (c d : Bool) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    returnWeight d p K = (1-p)*returnWeight c 0 K + p*returnWeight false 1 K := by
  rw [returnWeight_eq _ _ hp hu, returnWeight_eq _ _ le_rfl zero_le_one,
    returnWeight_eq _ _ zero_le_one le_rfl]
  simp [observed]

theorem calibrated (K : Family L) (c d : Bool) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (sep : returnWeight c 0 K ≠ returnWeight false 1 K) :
    p = (returnWeight c 0 K - returnWeight d p K) /
      (returnWeight c 0 K - returnWeight false 1 K) := by
  rw [eq_div_iff (sub_ne_zero.mpr sep), calibration_line K c d hp hu]
  ring

/-- The three-arm estimate pays two error budgets because the endpoint
errors enter as a convex combination. Only the measured contrast is needed. -/
theorem calibrated_error (K : Family L) (c d : Bool) {p G A T ε : ℝ}
    (hp : 0 ≤ p) (hu : p ≤ 1) (sep : G ≠ T)
    (hG : |G-returnWeight c 0 K| ≤ ε) (hA : |A-returnWeight d p K| ≤ ε)
    (hT : |T-returnWeight false 1 K| ≤ ε) :
    |p-(G-A)/(G-T)| ≤ 2*ε/|G-T| := by
  rw [calibration_line K c d hp hu] at hA
  have h := sub_ne_zero.mpr sep
  rw [sub_div' h, abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  obtain ⟨g₁,g₂⟩ := abs_le.mp hG
  obtain ⟨a₁,a₂⟩ := abs_le.mp hA
  obtain ⟨t₁,t₂⟩ := abs_le.mp hT
  have x := sub_nonneg.mpr hu
  apply abs_le.mpr
  constructor
  · linarith only [a₁, mul_le_mul_of_nonneg_left g₂ x, mul_le_mul_of_nonneg_left t₂ hp]
  · linarith only [a₂, mul_le_mul_of_nonneg_left g₁ x, mul_le_mul_of_nonneg_left t₁ hp]

end ClockNetwork.PassageFit
