import SplitSqueezeBandMoment
import SplitSqueezeOptimize

/-! # From vacuum moments to the probability of a generator pulse -/
noncomputable section
namespace ADM.Split.Squeeze.Band
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
open Cost
variable {j : ℕ}
open scoped InnerProductSpace ComplexConjugate
open LocalPulse

theorem moments : ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ (j : ℕ), 20 ≤ j →
    ∀ d r : ℝ, d ≠ 0 → b ≤ ‖A j d r ground‖ ∧ ‖A j d r (A j d r ground)‖ ≤ C := by
  obtain ⟨D,hD,H⟩ := size_control
  obtain ⟨C,hC,F⟩ := fourth
  refine ⟨D⁻¹,Real.sqrt C, by positivity,by positivity,?_⟩
  intro j hj d r hd
  have hp := size_pos (W.index j) hd r
  constructor
  · rw [A,ground,ContinuousLinearMap.smul_apply,capped_vacuum (show 10 ≤ j by omega),
      norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      le_inv_mul_iff₀ hp,← div_eq_mul_inv,div_le_iff₀ hD,mul_comm _ D]
    exact H _ (W.index_ge j) d r
  · apply Real.le_sqrt_of_sq_le
    rw [moment_identity hj]
    exact F j d r hd

/-- The frequency scale converts physical times to dimensionless arguments. -/
def frequency (n : ℕ) (d r : ℝ) := size n d r / (d^2 * r)

def physical (j : ℕ) (d r : ℝ) : Slice.Pair.Op Finite.Space :=
  (((d^2*r)⁻¹ : ℝ):ℂ) • capped j d r

def survival (j : ℕ) (d r e t : ℝ) :=
  ‖⟪ground,Slice.kick t ((e:ℂ) • (1 : Slice.Pair.Op Finite.Space) - physical j d r) ground⟫_ℂ‖^2

theorem physical_eq (j : ℕ) {d : ℝ} (hd : d ≠ 0) (r : ℝ) :
    physical j d r = (frequency (W.index j) d r : ℂ) • A j d r := by
  rw [physical,A,smul_smul,←Complex.ofReal_mul,frequency,div_mul_eq_mul_div,
    mul_inv_cancel₀ (size_pos _ hd _).ne',one_div]

theorem survival_eq (j : ℕ) {d : ℝ} (hd : d ≠ 0) (r e t : ℝ) :
    survival j d r e t =
      ‖⟪ground,evolve (A j d r) (t * frequency (W.index j) d r) ground⟫_ℂ‖^2 := by
  rw [survival,return_shift,physical_eq j hd,evolve_scale]

theorem frequency_pos (n : ℕ) {d r : ℝ} (hd : d ≠ 0) (hr : 0 < r) :
    0 < frequency n d r := div_pos (size_pos _ hd _) (mul_pos (sq_pos_of_ne_zero hd) hr)

#print axioms moments
#print axioms physical_eq
#print axioms survival_eq
#print axioms frequency_pos

end ADM.Split.Squeeze.Band
