import HorizontalGaugeDisk

/-! # Failure even as forms for arbitrary symmetric normal operators

The only extra input on the common domain is membership of a single
explicit family of superpositions. Neither density-sector conservation,
graph preservation nor a first-variation formula is needed. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory
namespace Blocks
variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} {d : Blocks Ω E}
    {B : Ω → ℝ} {h : d.Observed μ B}
    {I : ℕ → Type} [∀ n, Fintype (I n)]
    {D : Submodule ℂ (Lp ℂ 2 μ)}

def Family (h : d.Observed μ B) (x : Lp ℂ 2 μ) (D : Submodule ℂ (Lp ℂ 2 μ)) : Prop :=
  ∀ a : Disk.Coeff, (∑' j : ℕ, a j • ((2:ℂ)^j • h.op j x)) ∈ D

private theorem sum_bound (h : d.Observed μ B) (x : Lp ℂ 2 μ)
    (hs : ∀ j, d.δ j ≤ ((1:ℝ)/4)^j) :
    Summable (fun j : ℕ => ‖(2:ℂ)^j • h.op j x‖) := by
  have ht := (summable_geometric_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_right ‖x‖
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) ht
  rw [norm_smul,norm_pow,Complex.norm_ofNat]
  have hb : ‖h.op j x‖ ≤ ((1:ℝ)/4)^j * ‖x‖ := by
    refine ((h.op j).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (h.bound j).trans ((half_le_self (d.scale j).1.le).trans (hs j))
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2:ℝ)^j)).trans ?_
  rw [← mul_assoc,← mul_pow]
  norm_num

private theorem shrink : Tendsto (fun j : ℕ => ((2:ℂ)^j)⁻¹) atTop (𝓝 0) := by
  simp_rw [← inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)

theorem no_normal (x : D) (hx : x.val ≠ 0) (A : Approx h x.val I)
    (hs : ∀ j, d.δ j ≤ ((1:ℝ)/4)^j)
    (hd : Dense (D : Set (Lp ℂ 2 μ))) (hm : Family h x.val D)
    (H K : D →ₗ[ℂ] Lp ℂ 2 μ)
    (hH : ∀ a b : D, ⟪H a,b.val⟫_ℂ = ⟪a.val,H b⟫_ℂ)
    (hK : ∀ a b : D, ⟪K a,b.val⟫_ℂ = ⟪a.val,K b⟫_ℂ)
    (scale : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∃ y : D, y.val = h.op j x.val ∧
      ∀ᶠ n in atTop, C ≤ ‖A.spatial j n -
        scale * (⟪H y,K x⟫_ℂ - ⟪K y,H x⟫_ℂ)‖ := by
  have hs' := sum_bound h x.val hs
  have hmem (j : ℕ) : h.op j x.val ∈ D := by
    simpa only [inv_smul_smul₀ (pow_ne_zero j (by norm_num : (2:ℂ) ≠ 0))] using
      Disk.contains hs' hm j (((2:ℂ)^j)⁻¹)
  let y (j : ℕ) : D := ⟨h.op j x.val,hmem j⟩
  have hy (j : ℕ) : (y j).val = ((2:ℂ)^j)⁻¹ • ((2:ℂ)^j • h.op j x.val) :=
    (inv_smul_smul₀ (pow_ne_zero j (by norm_num : (2:ℂ) ≠ 0)) _).symm
  have hu := Disk.automatic H hd hH hs' hm shrink y hy
  have hv := Disk.automatic K hd hK hs' hm shrink y hy
  have hl : Tendsto (fun j => ‖scale * (⟪H (y j),K x⟫_ℂ - ⟪K (y j),H x⟫_ℂ)‖)
      atTop (𝓝 0) := by
    simpa using (((hu.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=K x))).sub
      (hv.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=H x)))).const_mul scale).norm
  obtain ⟨C,hC,he⟩ := A.drift hx
  refine ⟨C/2,half_pos hC,?_⟩
  filter_upwards [he,hl.eventually (gt_mem_nhds (half_pos hC))] with j hj hg
  refine ⟨y j,rfl,?_⟩
  filter_upwards [hj] with n hn
  exact (show C/2 ≤ ‖A.spatial j n‖ -
    ‖scale * (⟪H (y j),K x⟫_ℂ - ⟪K (y j),H x⟫_ℂ)‖ by linarith only [hn,hg]).trans
      (norm_sub_norm_le _ _)

end Blocks
#print axioms Blocks.no_normal
end ADM.MovingGauge.Horizontal
