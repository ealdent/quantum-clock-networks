import MovingGaugeVolume

/-! # Quantitative uncertainty for the spatial generator -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Slice Slice.GroupLaw Slice.Pair
open scoped ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : ℝ → Op E} {T : Op E} {τ : ℝ}

theorem Character.uncertainty (h : Character U T τ) (hu : GroupLaw U)
    (ht : IsSelfAdjoint T) (x : ↥(domain U)) (a b : ℝ) :
    |τ| * ‖⟪T (x.val-T x.val),x.val⟫_ℂ‖ ≤
      2 * ‖T x.val-(a:ℂ) • x.val‖ * ‖energy U x-(b:ℂ) • x.val‖ := by
  obtain ⟨y,hy,hv⟩ := h.graph hu x
  have hc : energy U y = T (energy U x) + (Complex.I*(τ:ℂ)) • T (x.val - T x.val) := by
    rw [energy_eq,energy_eq,hv,smul_add,map_smul,← Complex.coe_smul,smul_smul]
  have hh := hu.symmetric y x
  have ht' (u v : E) : ⟪T u,v⟫_ℂ = ⟪u,T v⟫_ℂ := ht.isSymmetric _ _
  rw [hy,hc,inner_add_left,ht' (energy U x) x.val,inner_smul_left,
    map_mul,Complex.conj_I,Complex.conj_ofReal] at hh
  let u := T x.val-(a:ℂ) • x.val
  let v := energy U x-(b:ℂ) • x.val
  have he : ⟪u,v⟫_ℂ-⟪v,u⟫_ℂ =
      (-Complex.I*(τ:ℂ)) * ⟪T (x.val-T x.val),x.val⟫_ℂ := by
    unfold u v
    simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,hu.symmetric x x,ht' x.val x.val]
    linear_combination -hh
  have hn := norm_sub_le ⟪u,v⟫_ℂ ⟪v,u⟫_ℂ
  rw [he,norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs] at hn
  exact hn.trans ((add_le_add (norm_inner_le_norm u v) (norm_inner_le_norm v u)).trans_eq
    (by dsimp only [u,v]; ring))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Op (Lp ℂ 2 μ)} {U : ℝ → Op (Lp ℂ 2 μ)} {θ : Ω → ℝ}

/-- No nonzero eigenstate, even allowing a phase velocity. -/
theorem no_eigen (h : Character U T τ) (hu : GroupLaw U)
    (hs : IsSelfAdjoint T) (ht : Reads T θ)
    (he : ∀ᵐ z ∂μ, 0 < θ z ∧ θ z < 1) (hr : τ ≠ 0)
    (x : ↥(domain U)) (hx : x.val ≠ 0) (b : ℝ) :
    energy U x ≠ (b:ℂ) • x.val := by
  have hp := volume_positive (b:=fun _ => 1) (y:=x.val) ht he hx
    (Eventually.of_forall fun _ => by simp) (Eventually.of_forall fun _ => zero_lt_one)
  have hpos := mul_pos (abs_pos.mpr hr) (hp.trans_le (Complex.re_le_norm _))
  intro hc
  have hh := h.uncertainty hu hs x 0 b
  rw [hc,sub_self,norm_zero,mul_zero] at hh
  exact hpos.not_ge hh

#print axioms Character.uncertainty
#print axioms no_eigen
end ADM.MovingGauge
