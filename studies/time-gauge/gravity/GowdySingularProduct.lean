import GowdyProductSlot
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Vanishing matrix coefficients in a countable tensor product

Pick one frequency where both finite tensor words are still in the
reference state. Covariance of a reflection at this frequency factors
its vacuum overlap out of the coefficient. Equicontinuity then allows
both words to be replaced by arbitrary vectors in the completion. -/
noncomputable section
namespace ADM.Gowdy.Singular
open Product Filter
open scoped Topology InnerProductSpace NNReal
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {h : Vacuum H} {U : ℕ → Op H} {A : Op (Space h)}

theorem tail_bound (ha : Implements h U A) (i : ℕ) (f g : Word h)
    (hf : f.val i = h.val) (hg : g.val i = h.val) :
    ‖⟪A (ket f),ket g⟫_ℂ‖ ≤ ‖⟪h.val,U i h.val⟫_ℂ‖ * (‖ket f‖ * ‖ket g‖) := by
  have hf' := slot_self f i
  rw [hf] at hf'
  have hi : site h i (mirror (U i h.val)) (A (ket f)) = A (ket f) := by
    rw [← ha i (mirror h.val) _ (mirror_intertwines h (U i)),← hf',site_slot,
      mirror_apply _ h.property,vacuum_inner,mul_one,two_smul,add_sub_cancel_right]
  have he := (site h i (mirror (U i h.val))).inner_map_map (A (ket f)) (ket g)
  rw [hi,mirror_site h (U i) i g hg,inner_sub_right,inner_smul_right] at he
  have he' : ⟪A (ket f),ket g⟫_ℂ =
      ⟪U i h.val,h.val⟫_ℂ * ⟪A (ket f),site h i (U i) (ket g)⟫_ℂ := by
    linear_combination -(1/2:ℂ) * he
  rw [he',norm_mul,norm_inner_symm (U i h.val)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_inner_le_norm _ _).trans (by rw [A.norm_map,LinearIsometryEquiv.norm_map])

variable {ι : Type} {l : Filter ι}

theorem weak_of_words {v : ι → Space h} {C : ℝ≥0} (hv : ∀ t, ‖v t‖ ≤ C)
    (hw : ∀ g : Word h, Tendsto (fun t => ⟪v t,ket g⟫_ℂ) l (𝓝 0))
    (x : Space h) : Tendsto (fun t => ⟪v t,x⟫_ℂ) l (𝓝 0) := by
  have he : UniformEquicontinuous (fun t (y : Space h) => ⟪v t,y⟫_ℂ) := by
    refine LipschitzWith.uniformEquicontinuous _ C fun t =>
      LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm,dist_eq_norm,← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hv t) (norm_nonneg _))
  refine Product.induction (P := fun y => Tendsto (fun t => ⟪v t,y⟫_ℂ) l (𝓝 0)) x
    (he.equicontinuous.isClosed_setOf_tendsto continuous_const) hw ?_ ?_ ?_
  · simp only [inner_zero_right]
    exact tendsto_const_nhds
  · intro a b ha hb
    simpa only [inner_add_right,add_zero] using ha.add hb
  · intro c a ha
    simpa only [inner_smul_right,mul_zero] using ha.const_mul c

theorem weak_product (T : ι → ℕ → Op H) (R : ι → Op (Space h))
    (hr : ∀ t, Implements h (T t) (R t))
    (hl : ∀ i, Tendsto (fun t => ‖⟪h.val,T t i h.val⟫_ℂ‖) l (𝓝 0))
    (x y : Space h) : Tendsto (fun t => ⟪R t x,y⟫_ℂ) l (𝓝 0) := by
  have aux (f : Word h) : Tendsto (fun t => ⟪R t (ket f),y⟫_ℂ) l (𝓝 0) := by
    refine weak_of_words (C := ‖ket f‖₊) (v := fun t => R t (ket f))
      (fun t => ((R t).norm_map _).le) (fun g => ?_) y
    let i := max (level f) (level g)
    have hi : Tendsto (fun t => ‖⟪h.val,T t i h.val⟫_ℂ‖ * (‖ket f‖ * ‖ket g‖)) l (𝓝 0) := by
      simpa only [zero_mul] using (hl i).mul_const (‖ket f‖ * ‖ket g‖)
    exact squeeze_zero_norm (fun t => tail_bound (hr t) i f g
      (after_level f i (le_max_left _ _)) (after_level g i (le_max_right _ _))) hi
  have sym (w : Space h) (t : ι) : ‖⟪(R t).symm y,w⟫_ℂ‖ = ‖⟪R t w,y⟫_ℂ‖ := by
    rw [← (R t).inner_map_map ((R t).symm y) w,(R t).apply_symm_apply,norm_inner_symm]
  have hadj : Tendsto (fun t => ⟪(R t).symm y,x⟫_ℂ) l (𝓝 0) := by
    refine weak_of_words (C := ‖y‖₊) (v := fun t => (R t).symm y)
      (fun t => ((R t).symm.norm_map _).le) (fun f => ?_) x
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [sym] using tendsto_zero_iff_norm_tendsto_zero.mp (aux f)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [sym] using tendsto_zero_iff_norm_tendsto_zero.mp hadj

#print axioms tail_bound
#print axioms weak_of_words
#print axioms weak_product
end ADM.Gowdy.Singular
