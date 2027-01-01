import GowdyVolumeRotorSlope
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Regularizing a packet near scale zero

For a packet f take gₙ = f/(sₙ+|k|), Fₙ = k gₙ with positive
sₙ tending to zero. The first filtered pair controls the component
parallel to Fₙ uniformly in n.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History MeasureTheory Filter ArealFourier VolumeProp
open scoped InnerProductSpace Topology ENNReal
set_option maxHeartbeats 1050000
set_option maxRecDepth 2600

def cutoff (n : ℕ) := 1 / ((n:ℝ)+1)
def soft (n : ℕ) (k : ℝ) := (cutoff n + |k|)⁻¹

theorem cutoff_pos (n : ℕ) : 0 < cutoff n := by unfold cutoff; positivity
theorem cutoff_bound (n : ℕ) : cutoff n ≤ 1 := by
  unfold cutoff
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))
theorem soft_pos (n : ℕ) (k : ℝ) : 0 < soft n k := by
  have := cutoff_pos n
  unfold soft
  positivity
theorem soft_cont (n : ℕ) : Continuous (soft n) := by
  have := cutoff_pos n
  exact (continuous_const.add continuous_abs).inv₀ (fun _ => by positivity)
theorem soft_le (n : ℕ) (k : ℝ) : soft n k ≤ (cutoff n)⁻¹ :=
  one_div_le_one_div_of_le (cutoff_pos n) (le_add_of_nonneg_right (abs_nonneg k)) |>
    fun h => by simpa only [one_div] using h
theorem soft_start (n : ℕ) (k : ℝ) : soft 0 k ≤ soft n k := by
  have := cutoff_pos n
  have hs : cutoff 0 = 1 := by norm_num [cutoff]
  exact one_div_le_one_div_of_le (by positivity : 0 < cutoff n + |k|)
      (add_le_add (show cutoff n ≤ cutoff 0 by rw [hs]; exact cutoff_bound n) le_rfl) |>
    fun h => by simpa only [one_div] using h

theorem soft_contract (n : ℕ) (k : ℝ) : ‖(k:ℂ) * (soft n k : ℂ)‖ ≤ 1 := by
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (soft_pos n k),soft,← div_eq_mul_inv]
  exact (div_le_one (add_pos_of_pos_of_nonneg (cutoff_pos n) (abs_nonneg k))).mpr
    (le_add_of_nonneg_left (cutoff_pos n).le)

theorem soft_limit {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun n => soft n k) atTop (𝓝 |k|⁻¹) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat.add
    (tendsto_const_nhds (x := |k|))).inv₀ (by simpa using hk)
  simpa only [zero_add,soft,cutoff] using h

def SoftPair (f : Weyl.H) (n : ℕ) (F g : Weyl.H) : Prop :=
  ∀ᵐ k : ℝ ∂volume, F k = (k:ℂ) * (soft n k : ℂ) * f k ∧ g k = (soft n k : ℂ) * f k

theorem soft_pair (f : Weyl.H) (n : ℕ) : ∃ F g : Weyl.H, SoftPair f n F g := by
  have hF : MemLp (fun k : ℝ => (k:ℂ) * (soft n k : ℂ) * f k) 2 volume := by
    refine (Lp.memLp f).of_le
      ((Complex.continuous_ofReal.mul (Complex.continuous_ofReal.comp
        (soft_cont n))).aestronglyMeasurable.mul (Lp.memLp f).1) ?_
    refine ae_of_all _ fun k => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (soft_contract n k)
  have hg : MemLp (fun k : ℝ => (soft n k : ℂ) * f k) 2 volume := by
    refine ((Lp.memLp f).const_mul (((cutoff n)⁻¹:ℝ):ℂ)).of_le
      ((Complex.continuous_ofReal.comp (soft_cont n)).aestronglyMeasurable.mul
        (Lp.memLp f).1) ?_
    refine ae_of_all _ fun k => ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (soft_pos n k),abs_of_pos (inv_pos.mpr (cutoff_pos n))]
    exact mul_le_mul_of_nonneg_right (soft_le n k) (norm_nonneg _)
  exact ⟨hF.toLp _,hg.toLp _,(hF.coeFn_toLp.and hg.coeFn_toLp)⟩

variable {f F g : Weyl.H} {n : ℕ}

theorem SoftPair.reciprocal (h : SoftPair f n F g) : Reciprocal F g := by
  filter_upwards [h] with k hk
  rw [hk.1,hk.2,smul_eq_mul,mul_assoc]

theorem SoftPair.norm_bound (h : SoftPair f n F g) : ‖F‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h] with k hk
  rw [hk.1,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (soft_contract n k)

theorem SoftPair.ne_zero (h : SoftPair f n F g) (hf : f ≠ 0) : F ≠ 0 := by
  intro he
  apply hf
  apply Lp.ext
  have h₀ : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [h,h₀,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with k hk hn hz
  have hp := hk.1
  rw [he,hz,Pi.zero_apply] at hp
  rw [hz,Pi.zero_apply]
  exact (mul_eq_zero.mp hp.symm).resolve_left (mul_ne_zero (Complex.ofReal_ne_zero.mpr hn)
    (Complex.ofReal_ne_zero.mpr (soft_pos n k).ne'))

theorem SoftPair.anchor {F₀ g₀ : Weyl.H} (h : SoftPair f n F g)
    (h₀ : SoftPair f 0 F₀ g₀) (z : ℂ) : ‖g₀ - z • F₀‖ ≤ ‖g - z • F‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h,h₀,Lp.coeFn_sub g₀ (z • F₀),Lp.coeFn_sub g (z • F),
    Lp.coeFn_smul z F₀,Lp.coeFn_smul z F] with k hk h₁ hs ht hu hv
  rw [hs,ht,Pi.sub_apply,Pi.sub_apply,hu,hv,Pi.smul_apply,Pi.smul_apply,
    h₁.1,h₁.2,hk.1,hk.2,smul_eq_mul,smul_eq_mul]
  have he (u : ℂ) : u * f k - z * ((k:ℂ) * u * f k) = u * (f k - z * k * f k) := by ring
  rw [he,he,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (soft_pos 0 k),abs_of_pos (soft_pos n k)]
  exact mul_le_mul_of_nonneg_right (soft_start n k) (norm_nonneg _)

#print axioms cutoff
#print axioms soft
#print axioms cutoff_pos
#print axioms cutoff_bound
#print axioms soft_pos
#print axioms soft_cont
#print axioms soft_le
#print axioms soft_start
#print axioms soft_contract
#print axioms soft_limit
#print axioms SoftPair
#print axioms soft_pair
#print axioms SoftPair.reciprocal
#print axioms SoftPair.norm_bound
#print axioms SoftPair.ne_zero
#print axioms SoftPair.anchor
end ADM.Gowdy.VolumeRotor
