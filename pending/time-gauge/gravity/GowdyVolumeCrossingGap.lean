import GowdyVolumeCrossingOrientation

/-! # Either orientation alone has a strictly unsharp crossing effect at every log area -/
noncomputable section
namespace ADM.Gowdy.VolumeCrossing
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model E)

open ArealHardy (pos neg pos_inner neg_inner pos_add_neg pos_neg_sq)
open VolumeCompress (Q Q_apply Q_idem Q_inner incoming comparison coefficient)

theorem negative_leakage (c : ℝ) {v : E} (hv : ‖v‖ = 1) :
    1 / Real.pi ≤ ‖pos (Q c (comparison c v))‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (pos (Q c (comparison c v))) (incoming c v)
  rw [pos_inner,VolumeCompress.incoming_pos,Q_inner,coefficient,inner_self_eq_norm_sq_to_K,
    hv,RCLike.ofReal_one,one_pow,mul_one,norm_div,norm_neg,Complex.norm_I,Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le,VolumeCompress.incoming_norm,hv,mul_one] at h
  exact h

theorem negative_defect (c : ℝ) {x : Kin E} (hx : neg x = x) :
    (⟪x,localEffect false c x - localEffect false c (localEffect false c x)⟫_ℂ).re =
      ‖pos (Q c x)‖^2 := by
  have hh (w : Kin E) : localEffect false c w = neg (Q c (neg w)) := rfl
  have h (w y : Kin E) : ⟪localEffect false c w,y⟫_ℂ = ⟪w,localEffect false c y⟫_ℂ := by
    rw [hh,hh,neg_inner,Q_inner,neg_inner]
  have h₁ : (⟪x,localEffect false c (localEffect false c x)⟫_ℂ).re = ‖localEffect false c x‖^2 :=
    by rw [← h];exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h₂ : (⟪x,localEffect false c x⟫_ℂ).re = ‖Q c x‖^2 := by
    rw [hh,← neg_inner,hx,← inner_self_eq_norm_sq (𝕜 := ℂ),Q_inner,Q_idem]
    rfl
  rw [inner_sub_right,Complex.sub_re,h₁,h₂,hh,hx]
  linarith [pos_neg_sq (Q c x)]

theorem local_gap [Nontrivial E] (s : Bool) (c : ℝ) :
    ∃ x : Kin E, ‖x‖ = 1 ∧ orientation s x = x ∧
      (1 / Real.pi)^2 ≤ (⟪x,localEffect s c x - localEffect s c (localEffect s c x)⟫_ℂ).re := by
  cases s
  · obtain ⟨v,hv⟩ := ArealHardy.unit_value (E := E)
    have h := pos_add_neg (comparison c v)
    rw [VolumeCompress.comparison_pos,zero_add] at h
    refine ⟨comparison c v,(VolumeCompress.comparison_norm c v).trans hv,h,?_⟩
    rw [negative_defect c h]
    exact pow_le_pow_left₀ (by positivity) (negative_leakage c hv) _
  · exact VolumeCompress.witness c

theorem threshold_gap [Nontrivial E] (s : Bool) (c b : ℝ) :
    let D := effect A s c (measurableSet_Iic (a := b))
    ∃ x : Kin E, ‖x‖ = 1 ∧ orientation s x = x ∧
      (1 / Real.pi)^2 ≤ (⟪x,D x - D (D x)⟫_ℂ).re := by
  obtain ⟨v,hv,hp,hh⟩ := local_gap (E := E) s c
  obtain ⟨x,rfl⟩ := ((history A).U 0 b).surjective v
  rw [LinearIsometryEquiv.norm_map] at hv
  refine ⟨x,hv,((history A).U 0 b).injective ?_,?_⟩
  · exact (orientation_preserved A s 0 b x).trans hp
  · dsimp only
    rw [← ((history A).U 0 b).inner_map_map,map_sub,effect_by,effect_by,effect_by]
    exact hh

#print axioms negative_leakage
#print axioms negative_defect
#print axioms local_gap
#print axioms threshold_gap

end ADM.Gowdy.VolumeCrossing
