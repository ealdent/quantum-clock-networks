import LapsePairMetric

/-! # Orthogonal splitting of normal outputs over the reals -/
noncomputable section
namespace ADM.LapseShell.Dual.Split
open Filter Set Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The projection is applied to measured vectors only. Neither projection
is required to commute with the position algebra or multiplication by i. -/
structure Cut (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  keep : E →+ E
  drop : E →+ E
  pair (x y : E) : realPair (keep x) (keep y) + realPair (drop x) (drop y) = realPair x y

variable (J : Cut E)

theorem Cut.le (x : E) : ‖J.keep x‖^2 + ‖J.drop x‖^2 = ‖x‖^2 := by
  have he (y : E) : realPair y y = ‖y‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) y
  simpa only [he] using J.pair x x

theorem Cut.keep_le (x : E) : ‖J.keep x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (J.le x)) (norm_nonneg _)

theorem Cut.drop_le (x : E) : ‖J.drop x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq (J.le x)) (norm_nonneg _)

theorem Cut.test (x : E) {y : E} (hy : J.drop y = 0) :
    realPair (J.keep x) (J.keep y) = realPair x y := by
  simpa only [hy,realPair,inner_zero_right,Complex.zero_re,add_zero] using J.pair x y

section
local instance realE : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
variable [CompleteSpace E]

/-- Keep the real orthogonal complement of a family of exceptional
directions, discarding exactly their closed real span. -/
def remove (S : Set E) : Cut E :=
  let K := (Submodule.span ℝ S)ᗮ
  { keep := K.starProjection.toLinearMap.toAddMonoidHom
    drop := Kᗮ.starProjection.toLinearMap.toAddMonoidHom
    pair := fun x y => by
      have pr (W : Submodule ℝ E) [W.HasOrthogonalProjection] :
          ⟪W.starProjection x, W.starProjection y⟫_ℝ = ⟪x,W.starProjection y⟫_ℝ := by
        rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr
          (show W.starProjection y ∈ W from (W.orthogonalProjection y).property)]
      change ⟪K.starProjection x,K.starProjection y⟫_ℝ +
        ⟪Kᗮ.starProjection x,Kᗮ.starProjection y⟫_ℝ = ⟪x,y⟫_ℝ
      rw [pr,pr,← inner_add_right,K.starProjection_add_starProjection_orthogonal] }

theorem remove_kills {S : Set E} {x : E} (hx : x ∈ S) : (remove S).keep x = 0 :=
  Submodule.starProjection_orthogonal_apply_eq_zero (Submodule.subset_span hx)

theorem remove_preserves {S : Set E} {x : E} (hx : ∀ y ∈ S, realPair y x = 0) :
    (remove S).drop x = 0 := by
  have hs : Submodule.span ℝ S ≤ (Submodule.span ℝ {x})ᗮ := by
    apply Submodule.span_le.mpr
    intro y hy
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ((flip x y).trans (hx y hy))
  have hw : x ∈ (Submodule.span ℝ S)ᗮ := by
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro y hy
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hs hy)
  exact Submodule.starProjection_orthogonal_apply_eq_zero hw
end

#print axioms Cut.le
#print axioms Cut.keep_le
#print axioms Cut.drop_le
#print axioms Cut.test
#print axioms remove
#print axioms remove_kills
#print axioms remove_preserves

end ADM.LapseShell.Dual.Split
