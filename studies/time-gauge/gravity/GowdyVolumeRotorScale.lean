import GowdyVolumeRotorProduct

/-! # Testing every nonzero scale packet without a domain assumption

The multiplier k/(1+|k|) is bounded and nonzero almost everywhere.
Its output has square-integrable reciprocal scale, and it commutes
with each decomposable evolution. Product states remain products.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History MeasureTheory Filter ArealFourier VolumeProp
open scoped InnerProductSpace Topology
set_option maxHeartbeats 950000
set_option maxRecDepth 2800

private theorem scalar_mem (f : Weyl.H) {w : ℝ → ℝ} (hw : Continuous w)
    (hb : ∀ k, |w k| ≤ 1) :
    MemLp (fun k => (w k : ℂ) * f k) 2 (volume : Measure ℝ) := by
  refine (Lp.memLp f).of_le
    ((Complex.continuous_ofReal.comp hw).aestronglyMeasurable.mul (Lp.memLp f).1) ?_
  refine ae_of_all _ fun k => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb k)

def mask (k : ℝ) := k / (1 + |k|)

theorem mask_ne : ∀ᵐ k : ℝ ∂volume, (mask k : ℂ) ≠ 0 := by
  have h₀ : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [h₀] with k hk
  exact Complex.ofReal_ne_zero.mpr (div_ne_zero hk (by positivity))

theorem regularize {f : Weyl.H} (hf : f ≠ 0) :
    ∃ F g : Weyl.H, F ≠ 0 ∧ Reciprocal F g ∧
      ∀ᵐ k : ℝ ∂volume, F k = (mask k : ℂ) * f k := by
  have hF := scalar_mem f (w := mask)
    (continuous_id.div (continuous_const.add continuous_abs) (fun k => by positivity))
    (fun k => by
      rw [mask,abs_div,abs_of_pos (show (0:ℝ) < 1 + |k| by positivity)]
      exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one))
  have hg := scalar_mem f (w := fun k => (1+|k|)⁻¹)
    ((continuous_const.add continuous_abs).inv₀ (fun k => by positivity))
    (fun k => by
      rw [abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _)))
  refine ⟨hF.toLp _,hg.toLp _,?_,?_,hF.coeFn_toLp⟩
  · intro hz
    apply hf
    apply Lp.ext
    have he := hF.coeFn_toLp
    rw [hz] at he
    filter_upwards [he,mask_ne,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with k hk hn h₀
    rw [h₀,Pi.zero_apply] at hk ⊢
    exact (mul_eq_zero.mp hk.symm).resolve_left hn
  · unfold Reciprocal
    filter_upwards [hF.coeFn_toLp,hg.coeFn_toLp] with k hk hk'
    rw [hk,hk',smul_eq_mul,mask,div_eq_mul_inv,Complex.ofReal_mul,mul_assoc]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem scale_change (B : Model E) (a b : ℝ) (x : E) {f F : Weyl.H}
    (h : ∀ᵐ k : ℝ ∂volume, F k = (mask k : ℂ) * f k) :
    ∀ᵐ k : ℝ ∂volume, ((dynamics B).U a b (tensor F x)) k =
      (mask k : ℂ) • ((dynamics B).U a b (tensor f x)) k := by
  filter_upwards [dynamics_ae B a b (tensor F x),dynamics_ae B a b (tensor f x),
    tensor_ae F x,tensor_ae f x,h] with k hF hf hx hy hk
  rw [hF,hf,hx,hy,hk,← smul_smul,map_smul]

#print axioms mask
#print axioms mask_ne
#print axioms regularize
#print axioms scale_change
end ADM.Gowdy.VolumeRotor
