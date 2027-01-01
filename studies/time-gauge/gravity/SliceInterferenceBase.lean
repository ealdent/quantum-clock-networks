import SliceFamily

/-! # Normalized opposite-phase superpositions in a small launch interval -/
noncomputable section
namespace ADM.Slice.Interference
open Filter Set MeasureTheory Shift Pair
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {ξ ζ : H} {d r s t σ τ : ℝ}

def join (σ : ℝ) (ξ ζ : H) : H :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (ξ + (σ : ℂ) • ζ)

def state (d : ℝ) (ξ : H) (σ : ℝ) : H := join σ ξ (U d ξ)

theorem map_join (A : Op H) (σ : ℝ) (ξ ζ : H) :
    A (join σ ξ ζ) = join σ (A ξ) (A ζ) := by simp only [join,map_smul,map_add]

theorem inner_join (ξ ζ x y : H) (σ τ : ℝ) :
    ⟪join σ ξ ζ,join τ x y⟫_ℂ =
      (⟪ξ,x⟫_ℂ + (τ:ℂ) * ⟪ξ,y⟫_ℂ + (σ:ℂ) * ⟪ζ,x⟫_ℂ +
        (σ:ℂ) * (τ:ℂ) * ⟪ζ,y⟫_ℂ) / 2 := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  rw [join,join,inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,
    ← mul_assoc,← sq,inv_pow,hs]
  simp only [inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,Complex.conj_ofReal]
  ring

theorem join_supported {K : Set ℝ} (hξ : Supported K ξ) (hζ : Supported K ζ) (σ : ℝ) :
    Supported K (join σ ξ ζ) := by
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2 : ℂ)⁻¹ (ξ + (σ:ℂ) • ζ),
    Lp.coeFn_add ξ ((σ:ℂ) • ζ),Lp.coeFn_smul (σ:ℂ) ζ,hξ,hζ] with v ha hb hc hx hy h
  simp only [join,ha,Pi.smul_apply,hb,Pi.add_apply,hc,hx h,hy h,smul_zero,add_zero]

theorem support_mono {K L : Set ℝ} (h : Supported K ξ) (hs : K ⊆ L) : Supported L ξ := by
  filter_upwards [h] with v hv hn
  exact hv (mt (@hs _) hn)

theorem shifted (hξ : Supported (Icc 0 (d/2)) ξ) :
    Supported (Icc d (d/2 + d)) (U d ξ) := by
  simpa only [zero_add] using U_supported hξ d

theorem centered {T : ℝ} (hd : 0 < d) (hT : d/2 + d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) (σ : ℝ) :
    Supported (Family.center T) (state d ξ σ) := by
  apply join_supported
  · exact support_mono hξ (Icc_subset_Icc (by linarith) (by linarith))
  · exact support_mono (shifted hξ) (Icc_subset_Icc (by linarith) hT)

theorem disjoint_inner {a b c e : ℝ} (hξ : Supported (Icc a b) ξ)
    (hζ : Supported (Icc c e) ζ) (h : b < c) : ⟪ξ,ζ⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hξ,hζ] with x hx hy
  by_cases hmem : x ∈ Icc a b
  · rw [hy (fun hz => h.not_ge (hz.1.trans hmem.2)),inner_zero_right]
    rfl
  rw [hx hmem,inner_zero_left]
  rfl

theorem split_inner (hd : 0 < d) (hξ : Supported (Icc 0 (d/2)) ξ) :
    ⟪ξ,U d ξ⟫_ℂ = 0 := disjoint_inner hξ (shifted hξ) (half_lt_self hd)

theorem flip_zero (h : ⟪ξ,ζ⟫_ℂ = 0) : ⟪ζ,ξ⟫_ℂ = 0 := by
  rw [← inner_conj_symm, h, map_zero]

theorem state_inner (hd : 0 < d) (hξ : Supported (Icc 0 (d/2)) ξ)
    (hn : ‖ξ‖ = 1) (σ τ : ℝ) :
    ⟪state d ξ σ,state d ξ τ⟫_ℂ = (1 + (σ:ℂ) * (τ:ℂ)) / 2 := by
  have h := split_inner hd hξ
  rw [state,state,inner_join,h,flip_zero h,LinearIsometryEquiv.inner_map_map,
    inner_self_eq_norm_sq_to_K,hn]
  simp

theorem state_norm (hd : 0 < d) (hξ : Supported (Icc 0 (d/2)) ξ)
    (hn : ‖ξ‖ = 1) (hσ : σ^2 = 1) : ‖state d ξ σ‖ = 1 := by
  have hs : ‖state d ξ σ‖ ^ 2 = 1 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),state_inner hd hξ hn,
      ← sq,← Complex.ofReal_pow,hσ]
    norm_num
  nlinarith [norm_nonneg (state d ξ σ)]

theorem orthogonal (hd : 0 < d) (hξ : Supported (Icc 0 (d/2)) ξ)
    (hn : ‖ξ‖ = 1) : ⟪state d ξ 1,state d ξ (-1)⟫_ℂ = 0 := by
  rw [state_inner hd hξ hn]
  norm_num

#print axioms centered
#print axioms state_inner
#print axioms state_norm
#print axioms orthogonal

end ADM.Slice.Interference
