import TorusGravitonEnergy

/-! # Matched-width vacuum estimates on arbitrarily high modes -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

open Noise
open TensorForm (Index K K_ge_one K_pos)
open LatticeAtlas (envelope envelope_pos site)
open TorusAtlas.Clip (rawQ_cont rawP_cont)

def allowance (s : ℝ) := 1 + exp s + 2 / exp s

theorem one_allowance (s : ℝ) : 1 ≤ allowance s :=
  (le_add_of_nonneg_right (Real.exp_pos s).le).trans (le_add_of_nonneg_right (by positivity))

theorem allowance_positive (s : ℝ) : 0 < allowance s :=
  zero_lt_one.trans_le (one_allowance s)

theorem width_range (hm : Matched s β) (j : Index) :
    (β.width (site j))⁻¹ ≤ allowance s * K j ∧ β.width (site j) ≤ allowance s * K j := by
  have hk := K_ge_one j
  have hp := Real.exp_pos s
  rw [hm (site j),width,show siteFreq (site j) = K j from rfl]
  have h : 1/2 ≤ Real.sqrt (K j / 2) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hq : Real.sqrt (K j / 2) ≤ K j :=
    Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  constructor
  · refine le_trans (b:=2 / exp s) ?_ ?_
    · rw [inv_le_iff_one_le_mul₀ (by positivity),mul_comm]
      calc
        _ ≤ 2 * Real.sqrt (K j/2) := by linarith
        _ = _ := by field_simp
    exact (show 2 / exp s ≤ allowance s by unfold allowance; linarith).trans
      (le_mul_of_one_le_right (allowance_positive s).le hk)
  exact mul_le_mul (by unfold allowance; linarith [show 0 < 2 / exp s by positivity])
    hq (Real.sqrt_nonneg _) (allowance_positive s).le

theorem scale_shear (s d m : ℝ) : |d*m| ≤ |d*(m*allowance s)| := by
  rw [← mul_assoc,abs_mul (d*m),abs_of_pos (allowance_positive s)]
  exact le_mul_of_one_le_right (abs_nonneg _) (one_allowance _)

theorem inputQ (hm : Matched s β)
    (ρ : TorusQuantum.Width) (m : ℝ) :
    InputBound (rawQ β ρ m) (Real.sqrt 2 / ρ.val) (m * allowance s) := by
  refine ⟨(rawQ_cont β ρ).comp (continuous_const.prodMk continuous_id),?_,?_⟩
  · intro z g
    rw [rawQ,abs_mul,show Real.sqrt 2 * m / ρ.val = Real.sqrt 2 / ρ.val * m by ring]
    exact mul_le_mul (scale_shear _ _ _) (Complex.abs_re_le_norm _) (abs_nonneg _) (abs_nonneg _)
  intro z i
  simp only [rawQ,show envelope (idx (site i) 0) = envelope i from rfl,
    mul_div_cancel₀ _ (envelope_pos i).ne']
  rw [abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (abs_nonneg _)
  · rw [div_eq_mul_inv,abs_mul,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr (β.pos _)),abs_of_pos (K_pos i),
      abs_of_pos (allowance_positive _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (width_range hm i).1 (abs_nonneg _)
  split
  · exact (Complex.abs_re_le_norm _).trans (norm_add_le _ _)
  · exact (Complex.abs_im_le_norm _).trans (norm_sub_le _ _)

theorem inputP (hm : Matched s β)
    (ρ : TorusQuantum.Width) (m : ℝ) :
    InputBound (rawP β ρ m) (Real.sqrt 2 * ρ.val) (m * allowance s) := by
  refine ⟨(rawP_cont β ρ).comp (continuous_const.prodMk continuous_id),?_,?_⟩
  · intro z g
    rw [rawP,abs_mul,mul_right_comm (Real.sqrt 2) m ρ.val]
    exact mul_le_mul (scale_shear _ _ _) (Complex.abs_im_le_norm _) (abs_nonneg _) (abs_nonneg _)
  intro z i
  simp only [rawP,show envelope (idx (site i) 0) = envelope i from rfl,
    mul_div_cancel₀ _ (envelope_pos i).ne']
  rw [abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (abs_nonneg _)
  · rw [abs_mul,abs_mul,abs_mul,abs_of_pos (β.pos _),abs_of_pos (K_pos i),
      abs_of_pos (allowance_positive _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (width_range hm i).2 (abs_nonneg _)
  split
  · exact (Complex.abs_im_le_norm _).trans (norm_add_le _ _)
  · rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (norm_sub_le _ _)

#print axioms one_allowance
#print axioms allowance_positive
#print axioms width_range
#print axioms scale_shear
#print axioms inputQ
#print axioms inputP

end ADM.Quantum.Osgood.Pair
