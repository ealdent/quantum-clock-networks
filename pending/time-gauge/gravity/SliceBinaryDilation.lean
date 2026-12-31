import SliceBinaryDilationDense

/-! # High positive frequencies retain the entire operator norm of the noise -/
noncomputable section
namespace ADM.Slice.BinaryCell
open Set MeasureTheory Filter Pair Shift Hardy
open Gowdy.Weyl (fourier)
open GroupLaw (energy)
open scoped Topology InnerProductSpace InnerProduct ContDiff
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1350000

variable {T a b R B : ℝ}

/-- The norm on smooth finite bands above any fixed threshold controls
the whole operator whenever its output norm is invariant under dilation. -/
theorem tail_bound_iff {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (A : Space →L[ℂ] F)
    (hA : ∀ {T : ℝ} (hT : 0 < T) (x : Space), ‖A (resize hT x)‖ = ‖A x‖)
    (hB : 0 < B) {C : ℝ} (hC : 0 ≤ C) :
    (∀ D : ℝ, B < D → ∀ x : ↥(GroupLaw.domain Hardy.flow), ‖x.val‖ = 1 →
      Supported (Icc B D) (fourier (embed x.val)) → ‖A x.val‖ ≤ C) ↔ ‖A‖ ≤ C := by
  refine ⟨fun h => ?_,fun h D _ x hn _ => ?_⟩
  · have hband (x : Space) {a b : ℝ} (ha : 0 < a) (hb : a < b)
        (hp : Supported (Icc a b) (fourier (embed x))) : ‖A x‖ ≤ C * ‖x‖ := by
      by_cases hz : ‖x‖ = 0
      · simp only [norm_eq_zero.mp hz,map_zero,norm_zero,mul_zero,le_refl]
      let hT := div_pos ha hB
      let z := (‖x‖:ℂ)⁻¹ • x
      have hn : ‖z‖ = 1 := by
        rw [show z = (‖x‖:ℂ)⁻¹ • x from rfl,norm_smul,norm_inv,Complex.norm_real,
          Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ hz]
      have hs : Supported (Icc a b) (fourier (embed z)) := by
        rw [show z = (‖x‖:ℂ)⁻¹ • x from rfl,map_smul,map_smul]
        filter_upwards [Lp.coeFn_smul (‖x‖:ℂ)⁻¹ (fourier (embed x)),hp] with r hr hv hm
        rw [hr,Pi.smul_apply,hv hm,smul_zero]
      have hd : a/(a/B) = B := by field_simp
      have hc := resize_band hT hs
      rw [hd] at hc
      have hlt : B < b/(a/B) := hd.symm.trans_lt (div_lt_div_of_pos_right hb hT)
      have hm : ‖A (resize hT z)‖ ≤ C :=
        h _ hlt ⟨_,band_domain hc⟩ (((resize hT).norm_map z).trans hn) hc
      rw [hA,show z = (‖x‖:ℂ)⁻¹ • x from rfl,map_smul,
        norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_eq_div] at hm
      exact (div_le_iff₀ ((norm_nonneg _).lt_of_ne (Ne.symm hz))).mp hm
    apply A.opNorm_le_bound hC
    intro x
    obtain ⟨y,hy,hs⟩ := band_dense x
    refine le_of_tendsto_of_tendsto ((A.continuous.tendsto x).comp hy).norm
      (hy.norm.const_mul C) (Eventually.of_forall fun n => ?_)
    obtain ⟨a,b,ha,hb,hp⟩ := hs n
    exact hband (y n) ha hb hp
  exact (A.le_opNorm _).trans (by rw [hn,mul_one]; exact h)

/-- Compact-band tests above B have exactly the unrestricted optimal bound. -/
theorem noise_tail_iff (hB : 0 < B) {C : ℝ} (hC : 0 ≤ C) :
    (∀ D : ℝ, B < D → ∀ x : ↥(GroupLaw.domain Hardy.flow), ‖x.val‖ = 1 →
      Supported (Icc B D) (fourier (embed x.val)) → ‖(Q-Q*Q) x.val‖ ≤ C) ↔
      ‖Q-Q*Q‖ ≤ C :=
  tail_bound_iff _ (fun hT x => (noise_constant hT x).2) hB hC

theorem leak_invariant (hT : 0 < T) (x : Space) :
    ‖leak embed P (resize hT x)‖ = ‖leak embed P x‖ := by
  change ‖P (embed (resize hT x)) - embed (Q (resize hT x))‖ =
    ‖P (embed x) - embed (Q x)‖
  rw [Q_resize,resize_embed,resize_embed,P_dilate,← map_sub,(dilate hT).norm_map]

/-- The same sharp bound holds for the excess second moment itself. -/
theorem variance_tail_iff (hB : 0 < B) {C : ℝ} (hC : 0 ≤ C) :
    (∀ D : ℝ, B < D → ∀ x : ↥(GroupLaw.domain Hardy.flow), ‖x.val‖ = 1 →
      Supported (Icc B D) (fourier (embed x.val)) → (⟪x.val,(Q-Q*Q) x.val⟫_ℂ).re ≤ C) ↔
      ‖Q-Q*Q‖ ≤ C := by
  have he : intrinsic embed P = Q - Q*Q := by
    rw [intrinsic,sq,sq,gate.idem]; rfl
  rw [← he,intrinsic_norm embed gate.self,← Real.le_sqrt (norm_nonneg _) hC,
    ← tail_bound_iff _ leak_invariant hB (Real.sqrt_nonneg C)]
  simp only [intrinsic_state embed gate.self,Real.le_sqrt (norm_nonneg _) hC]

/-- No loss in the supremum even when only finite-energy, smooth states
at or above the specified cutoff are available. -/
theorem near_norm (hB : 0 < B) {C : ℝ} (hC : 0 ≤ C) (hc : C < ‖Q-Q*Q‖) :
    ∃ D : ℝ, B < D ∧ ∃ x : ↥(GroupLaw.domain Hardy.flow), ‖x.val‖ = 1 ∧
      Supported (Icc B D) (fourier (embed x.val)) ∧
      ContDiff ℝ ∞ (fun t : ℝ => Hardy.flow t x.val) ∧ C < ‖(Q-Q*Q) x.val‖ := by
  have hn := mt (noise_tail_iff hB hC).mp hc.not_ge
  push Not at hn
  obtain ⟨D,hD,x,hx,hb,h⟩ := hn
  exact ⟨D,hD,x,hx,hb,band_smooth hb,h⟩

#print axioms tail_bound_iff
#print axioms noise_tail_iff
#print axioms leak_invariant
#print axioms variance_tail_iff
#print axioms near_norm
end ADM.Slice.BinaryCell
