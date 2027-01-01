import GowdyDefect
import GowdyProbe

/-! # Canonical coherent preparation of the two Gowdy counterstreams -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Defect (K)

/-- A raw null branch of sign d at area one, expressed in the scaled
    canonical coordinates (Q_c, P_c, Q_s, P_s). The last entry is the
    shear from differentiating √t. -/
def launch (k d r : ℝ) : Label :=
  ⟨0,d*(r/Real.sqrt k),r/Real.sqrt k,(r/Real.sqrt k)/(2*k)⟩

def modePair (n : ℕ) (r : ℝ) (i : ℕ) : Label :=
  if i = 0 then launch 1 1 r else
    if i = n+1 then launch (K n) (-1) r else origin

def data (n : ℕ) (r : ℝ) : Modes :=
  ⟨modePair n r, n+2, fun i hi => by
    simp [modePair,show i ≠ 0 by omega,show i ≠ n+1 by omega]⟩

def input (n : ℕ) (r : ℝ) : Sector := gen (data n r)
def projection (n : ℕ) (r : ℝ) : fixed := avgMap (input n r)
def weight (n : ℕ) (r : ℝ) := ‖projection n r‖

/-- The vacuum fallback is irrelevant once the lower bound applies. -/
def prepared (n : ℕ) (r : ℝ) : fixed :=
  if weight n r = 0 then Physical.vacuum else ((weight n r : ℂ)⁻¹) • projection n r

theorem high_freq (n : ℕ) : freq (n+1) = K n := by
  simp [freq,K]
  ring

theorem low_freq : freq 0 = 1 := by simp [freq]

theorem low_data (n : ℕ) (r : ℝ) : (data n r).val 0 = launch 1 1 r := by
  simp [data,modePair]

theorem high_data (n : ℕ) (r : ℝ) : (data n r).val (n+1) = launch (K n) (-1) r := by
  simp [data,modePair]

theorem input_norm (n : ℕ) (r : ℝ) : ‖input n r‖ = 1 := by
  have h := gen_inner (data n r)
  rw [inner_self_eq_norm_sq_to_K] at h
  have H : ‖input n r‖^2 = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_pow,Complex.ofReal_one] using h
  nlinarith [norm_nonneg (input n r)]

theorem prepared_unit (n : ℕ) (r : ℝ) : ‖prepared n r‖ = 1 := by
  rw [prepared]
  split_ifs with h
  · exact vacuum_unit
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ weight n r from norm_nonneg _)]
  exact inv_mul_cancel₀ h

theorem prepared_test (n : ℕ) (r : ℝ) : prepared n r ∈ test := by
  rw [prepared]
  split_ifs
  · exact test_vacuum
  exact test.smul_mem _ (packet (data n r)).property

theorem prepared_eq (n : ℕ) (r : ℝ) :
    (weight n r : ℂ) • prepared n r = projection n r := by
  unfold prepared
  split_ifs with h
  · rw [h,Complex.ofReal_zero,zero_smul]
    exact (norm_eq_zero.mp h).symm
  rw [smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h),one_smul]

def density (k r : ℝ) := (1 + 1/(8*k^2)) * r^2/k

theorem orbit_distance {k d : ℝ} (hk : 0 < k) (hd : d^2 = 1) (r θ : ℝ) :
    Label.distanceSq (launch k d r) (Label.rot θ (launch k d r))/4 =
      density k r * (1-Real.cos θ) := by
  have hs : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have h : ∀ a b : ℝ,
      (Real.cos θ*a+Real.sin θ*b-a)^2 + (-Real.sin θ*a+Real.cos θ*b-b)^2 =
        2*(a^2+b^2)*(1-Real.cos θ) := by
    intro a b
    linear_combination (a^2+b^2) * Real.sin_sq_add_cos_sq θ
  have H (z : Label) : Label.distanceSq z (Label.rot θ z) =
      2 * (z.q^2+z.r^2+z.p^2+z.s^2) * (1-Real.cos θ) := by
    simp only [Label.distanceSq,Label.rot]
    linear_combination h z.q z.r + h z.p z.s
  rw [H]
  simp only [launch,density,mul_pow,div_pow,Real.sq_sqrt hk.le,hd]
  field_simp
  ring

theorem orbit_symp {k : ℝ} (hk : 0 < k) (d r θ : ℝ) :
    -Label.symp (launch k d r) (Label.rot θ (launch k d r))/2 =
      -d*r^2/k * Real.sin θ := by
  have hs := Real.sqrt_pos.mpr hk
  unfold Label.symp launch Label.rot
  dsimp only
  field_simp
  rw [Real.sq_sqrt hk.le]
  ring

theorem orbit_gram {k d : ℝ} (hk : 0 < k) (hd : d^2 = 1) (r θ : ℝ) :
    ⟪coherent (launch k d r),coherent (Label.rot θ (launch k d r))⟫_ℂ =
      phase (-d*r^2/k * Real.sin θ) * (Real.exp (-(density k r * (1-Real.cos θ))) : ℂ) := by
  rw [coherent_gram,orbit_symp hk,neg_div,orbit_distance hk hd]

#print axioms prepared_test
#print axioms prepared_unit
#print axioms orbit_gram

end ADM.Gowdy.Beam
