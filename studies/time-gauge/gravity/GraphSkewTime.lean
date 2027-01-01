import GraphSkewChannel
import GraphCurvatureOrbit

/-! # Divergence of the divided group commutator on every approach -/
noncomputable section
namespace ADM.GraphKinematics.Skew
open Filter MeasureTheory Finset
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000
set_option maxRecDepth 2400

variable {D E : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {s : Positions D E} {H G : s.Operator} {x y : E} {d : D → E} {L : D → ℂ}

open Curvature

theorem swap (t u : ℝ) (A B : E ≃ₗᵢ[ℂ] E) (z : E) :
    step t A (step u B z) - step u B (step t A z) =
      (t*u)⁻¹ • (A (B z) - B (A z)) := by
  simp only [step,← Complex.coe_smul,map_smul,map_sub,Complex.ofReal_mul,
    mul_inv,smul_sub,smul_smul,mul_comm ((u⁻¹:ℝ):ℂ)]
  abel

theorem generator_pair (x y : E) : ⟪-Complex.I • x,Complex.I • y⟫_ℂ = -⟪x,y⟫_ℂ := by
  rw [inner_smul_left,inner_smul_right]
  change conj (-Complex.I) * _ = _
  rw [map_neg,Complex.conj_I,neg_neg,← mul_assoc,Complex.I_mul_I,neg_one_mul]

/-- Even the extensions may vary. Only the two separate first-order limits
on the vacuum and the corresponding inverse limits on tests are used. -/
theorem divergent {ι : Type*} {l : Filter ι}
    {t u : ι → ℝ} {A B : ι → E ≃ₗᵢ[ℂ] E} {z : E}
    (hl : Unbounded s (channel s H G x y))
    (ha : ∀ b, Tendsto (fun i => step (t i) (A i).symm (s.J b)) l
      (𝓝 (Complex.I • H (s.insertion b))))
    (hb : ∀ b, Tendsto (fun i => step (u i) (B i).symm (s.J b)) l
      (𝓝 (Complex.I • G (s.insertion b))))
    (hx : Tendsto (fun i => step (u i) (B i) z) l (𝓝 (-Complex.I • x)))
    (hy : Tendsto (fun i => step (t i) (A i) z) l (𝓝 (-Complex.I • y))) :
    Tendsto (fun i => ‖(t i*u i)⁻¹ • (A i (B i z) - B i (A i z))‖) l atTop := by
  refine tendsto_atTop.2 fun C => ?_
  obtain ⟨b,hs⟩ := hl (max C 0) (le_max_right _ _)
  have ht := ((hx.inner (𝕜:=ℂ) (ha b)).sub (hy.inner (𝕜:=ℂ) (hb b))).norm
  rw [generator_pair,generator_pair,neg_sub_neg,←neg_sub,norm_neg] at ht
  filter_upwards [ht.eventually (lt_mem_nhds hs)] with i hi
  rw [← step_pair,← step_pair,← inner_sub_left,swap] at hi
  exact (le_max_left C 0).trans
    (lt_of_mul_lt_mul_right (hi.trans_le (norm_inner_le_norm _ _)) (norm_nonneg _)).le

theorem time {A B : ℝ → E ≃ₗᵢ[ℂ] E}
    (hl : Unbounded s (channel s H G x y)) (ha : ∀ z, A 0 z = z) (hb : ∀ z, B 0 z = z)
    (hA : ∀ b, HasDerivAt (fun t => (A t).symm (s.J b)) (Complex.I • H (s.insertion b)) 0)
    (hB : ∀ b, HasDerivAt (fun t => (B t).symm (s.J b)) (Complex.I • G (s.insertion b)) 0)
    (hx : HasDerivAt (fun u => B u (s.J 1)) (-Complex.I • x) 0)
    (hy : HasDerivAt (fun t => A t (s.J 1)) (-Complex.I • y) 0) :
    Tendsto (fun p : ℝ × ℝ =>
      ‖(p.1*p.2)⁻¹ • (A p.1 (B p.2 (s.J 1)) - B p.2 (A p.1 (s.J 1)))‖)
      (𝓝[≠] (0:ℝ) ×ˢ 𝓝[≠] (0:ℝ)) atTop := by
  have ha' (z : E) : (A 0).symm z = z := (A 0).injective (by rw [LinearIsometryEquiv.apply_symm_apply,ha])
  have hb' (z : E) : (B 0).symm z = z := (B 0).injective (by rw [LinearIsometryEquiv.apply_symm_apply,hb])
  exact divergent (A:=fun p : ℝ × ℝ => A p.1) (B:=fun p => B p.2) (t:=Prod.fst)
    (u:=Prod.snd) (z:=s.J 1) hl
    (fun b => (step_limit (U:=fun t => (A t).symm) (ha' _) (hA b)).comp tendsto_fst)
    (fun b => (step_limit (U:=fun t => (B t).symm) (hb' _) (hB b)).comp tendsto_snd)
    ((step_limit (hb _) hx).comp tendsto_snd) ((step_limit (ha _) hy).comp tendsto_fst)

#print axioms swap
#print axioms generator_pair
#print axioms divergent
#print axioms time

end ADM.GraphKinematics.Skew
