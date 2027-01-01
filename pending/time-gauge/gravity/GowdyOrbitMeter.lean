import GowdyOrbitMeterSweep
import GowdySingleDesign

/-!
# A calibrated local reading with a single spatial projection

The raw error scales inversely with the selected momentum radius.
For a normalized input the only further loss is the reciprocal of the
projection norm. A common lower bound on its square gives an estimate
independent of the number and the orientation of the other modes.
-/
noncomputable section
namespace ADM.Gowdy.OrbitMeter
open Weyl Physical Operator Single
open scoped InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2900
set_option maxRecDepth 3200

variable {S : Finset ℕ} {X Y : ℕ → ℝ} {r B : ℝ} {i : ℕ}

/-- The raw estimate needs no lower bound on the projection weight. -/
theorem raw_error (hr : 1 ≤ r) (hi : i ∈ S) (hρ : 0 < radius X Y i)
    (z : Point) (a : Pair) (c : ℝ) :
    ‖(calibrated X Y r i a c).B (raw S X Y r z) -
      response (c * signal i a z) • raw S X Y r z‖ ≤
      (|c| * gain i a z / 2) / (r * radius X Y i) := by
  have hp := mul_pos (zero_lt_one.trans_le hr) hρ
  obtain ⟨δ,hδ⟩ := active hi X Y r
  have he := projected_error hδ z a (c / (r * radius X Y i))
  rw [div_mul_cancel₀ _ hp.ne',abs_div,abs_of_pos hp] at he
  rw [raw,projection_eq,calibrated,OrbitPack.input]
  exact he.trans (le_of_eq (by ring))

theorem weighted_error (hr : 1 ≤ r) (hi : i ∈ S) (hρ : 0 < radius X Y i)
    (z : Point) (a : Pair) (c : ℝ) :
    OrbitPack.weight S X Y r * ‖(calibrated X Y r i a c).B (output S X Y r z) -
      response (c * signal i a z) • output S X Y r z‖ ≤
      (|c| * gain i a z / 2) / (r * radius X Y i) := by
  have he := raw_error hr hi hρ z a c
  rw [raw_eq,map_smul,smul_comm (response _),←smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ OrbitPack.weight S X Y r from norm_nonneg _)] at he
  exact he

theorem prepared_error (hr : 1 ≤ r) (hi : i ∈ S) (hρ : 0 < radius X Y i)
    (hw : 0 < OrbitPack.weight S X Y r) (z : Point) (a : Pair) (c : ℝ) :
    ‖(calibrated X Y r i a c).B (output S X Y r z) -
      response (c * signal i a z) • output S X Y r z‖ ≤
      (|c| * gain i a z / 2) / (r * radius X Y i) / OrbitPack.weight S X Y r := by
  rw [le_div_iff₀ hw,mul_comm]
  exact weighted_error hr hi hρ z a c

def cost (B : ℝ) (X Y : ℕ → ℝ) (i : ℕ) (a : Pair) (c : ℝ) (z : Point) :=
  (|c| * gain i a z / 2)^2 / (B * radius X Y i ^ 2)

theorem cost_cont (B : ℝ) (X Y : ℕ → ℝ) (i : ℕ) (a : Pair) (c : ℝ) :
    Continuous (cost B X Y i a c) :=
  (((continuous_const.mul (gain_cont i a)).div_const 2).pow 2).div_const _

private theorem scaled_error {A L ρ w : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hB : 0 < B) (hw : B / r ≤ w^2) (hn : 0 ≤ w * L)
    (he : w * L ≤ A / (r * ρ)) :
    L^2 ≤ A^2 / (B * ρ^2) / r := by
  have e := pow_le_pow_left₀ hn he 2
  rw [mul_pow,div_pow,mul_pow] at e
  have h := (mul_le_mul_of_nonneg_right hw (sq_nonneg L)).trans e
  field_simp at h ⊢
  exact h

/-- The same response as the original single-site dial, with the radius calibrated. -/
theorem approximate (hr : 1 ≤ r) (hi : i ∈ S) (hρ : 0 < radius X Y i) (hB : 0 < B)
    (hw : B / r ≤ OrbitPack.weight S X Y r ^ 2) (z : Point) (a : Pair) (c : ℝ) :
    ‖(calibrated X Y r i a c).B (output S X Y r z) -
      response (c * signal i a z) • output S X Y r z‖ ^ 2 ≤
      cost B X Y i a c z / r :=
  scaled_error (zero_lt_one.trans_le hr) hρ hB hw (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (weighted_error hr hi hρ z a c)

variable {K : Set Point}

/-- These tests change only the scale of each kick. The finite code is unchanged. -/
def tests (d : Design K) (X Y : ℕ → ℝ) (r : ℝ) (j : d.Setting) : Dial fixed :=
  calibrated X Y r j.1.val j.2.val d.c

theorem setting_error (d : Design K) (hr : 1 ≤ r) (hs : d.sites ⊆ S)
    (hρ : ∀ i ∈ d.sites, 0 < radius X Y i) (hB : 0 < B)
    (hw : B / r ≤ OrbitPack.weight S X Y r ^ 2) (z : Point) (j : d.Setting) :
    ‖(tests d X Y r j).B (output S X Y r z) -
      d.readings z j • output S X Y r z‖ ^ 2 ≤
      cost B X Y j.1.val j.2.val d.c z / r :=
  approximate hr (hs j.1.property) (hρ _ j.1.property) hB hw z j.2.val d.c

#print axioms raw_error
#print axioms weighted_error
#print axioms prepared_error
#print axioms cost
#print axioms cost_cont
#print axioms approximate
#print axioms tests
#print axioms setting_error

end ADM.Gowdy.OrbitMeter
