import Space
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Basic

/- When are there such accounts? For times with finitely many directions, one question is enough that changes smoothly, that sees every direction, and that comes near to what it was only after a short time. This covers a flat spacetime and any finite number of places with a clock each. -/
namespace Handful
universe v
open Space Straight Filter Topology

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {N : Type v} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- The question `Q`, moved along by `n`. -/
def moved (V : N → J →ₗᵢ[ℂ] J) (Q : J →L[ℂ] J) (n : N) : J →L[ℂ] J := (V n).toContinuousLinearMap ∘L Q ∘L (V (-n)).toContinuousLinearMap

variable {V : N → J →ₗᵢ[ℂ] J} {Q : J →L[ℂ] J}

omit [NormedSpace ℝ N] in
/-- Moving two questions together does not change how much they differ. -/
theorem same (none : ∀ x, V 0 x = x) (add : ∀ n m x, V (n + m) x = V n (V m x)) (a b : N) : ‖moved V Q a - moved V Q b‖ = ‖moved V Q (a - b) - moved V Q 0‖ := by
  have le : ∀ (n : N) (T : J →L[ℂ] J), ‖moved V T n‖ ≤ ‖T‖ := fun n T => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
    show ‖V n (T (V (-n) x))‖ ≤ _
    rw [LinearIsometry.norm_map]
    exact (T.le_opNorm _).trans (by rw [LinearIsometry.norm_map])
  have e : ∀ a b : N, moved V Q a - moved V Q b = moved V (moved V Q (a - b) - moved V Q 0) b := fun a b => by
    ext x
    show V a (Q (V (-a) x)) - V b (Q (V (-b) x)) = V b (V (a - b) (Q (V (-(a - b)) (V (-b) x))) - V 0 (Q (V (-0) (V (-b) x))))
    rw [map_sub, ← add, ← add, neg_zero, none, none, show b + (a - b) = a by abel, show -(a - b) + -b = -a by abel]
  have e' : moved V Q (a - b) - moved V Q 0 = moved V (moved V Q a - moved V Q b) (-b) := by
    ext x
    show V (a - b) (Q (V (-(a - b)) x)) - V 0 (Q (V (-0) x)) = V (-b) (V a (Q (V (-a) (V (- -b) x))) - V b (Q (V (-b) (V (- -b) x))))
    rw [map_sub, neg_neg, ← add, ← add, ← add, ← add, neg_add_cancel, neg_zero, none, none, show -b + a = a - b by abel, show -a + b = -(a - b) by abel]
  refine le_antisymm ?_ ?_
  · rw [e]; exact le _ _
  · rw [e']; exact le _ _

/-- The length of a direction is how fast the question changes in it. This is a length, if the question changes in every direction. -/
theorem lengths {L : N →L[ℝ] J →L[ℂ] J} (sees : Function.Injective L) : ∃ (K : Type v) (_ : NormedAddCommGroup K) (_ : NormedSpace ℝ K) (l : N ≃ₗ[ℝ] K), ∀ n, ‖l n‖ = ‖L n‖ :=
  ⟨N, NormedAddCommGroup.induced N (J →L[ℂ] J) L sees, NormedSpace.induced ℝ N (J →L[ℂ] J) L, LinearEquiv.refl ℝ N, fun _ => rfl⟩

/-- **Such accounts exist.** Let the motions `V n` go on in finitely many directions `n`. Let the question `Q` change smoothly, with the rate of change `L n` in the direction `n`. Let it come near to what it was only for small `n`. Measure the directions by how fast the question changes, as in `lengths`. Then the bare set of all `Q`, moved along by all `n`, has an account by times. -/
theorem made [FiniteDimensional ℝ N] (none : ∀ x, V 0 x = x) (add : ∀ n m x, V (n + m) x = V n (V m x)) (cont : ∀ n x, Continuous fun s : ℝ => V (s • n) x)
    {L : N →L[ℝ] J →L[ℂ] J} (d : HasFDerivAt (moved V Q) L 0) (away : ∀ ε > 0, ∃ δ > 0, ∀ n, ‖moved V Q n - moved V Q 0‖ < δ → ‖n‖ < ε) {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] (l : N ≃ₗ[ℝ] K) (ln : ∀ n, ‖l n‖ = ‖L n‖) :
    Times (fun (n : N) (_ : Unit) => moved V Q n) (fun a b => ‖moved V Q a - moved V Q b‖) l fun k => V (l.symm k) := by
  -- A direction is not longer than some multiple of the rate of change.
  obtain ⟨C, C0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ n, ‖n‖ ≤ C * ‖l n‖ := by
    have : FiniteDimensional ℝ K := l.finiteDimensional
    obtain ⟨C, C0, hC⟩ := (LinearMap.toContinuousLinearMap l.symm.toLinearMap).isBoundedLinearMap.bound
    exact ⟨C, C0, fun n => by have := hC (l n); rwa [show (LinearMap.toContinuousLinearMap l.symm.toLinearMap) (l n) = n from l.symm_apply_apply n] at this⟩
  exact {
    none := fun x => by show V (l.symm 0) x = x; rw [map_zero, none]
    add := fun n m x => by show V (l.symm (n + m)) x = V (l.symm n) (V (l.symm m) x); rw [map_add, add]
    cont := fun n x => by
      have := cont (l.symm n) x
      simpa only [map_smul] using this
    moves := fun n r r' h _ x => by
      have h : r' = r + l.symm n := l.injective (by rw [h, map_add, l.apply_symm_apply])
      show V (l.symm n) (V r (Q (V (-r) x))) = V r' (Q (V (-r') (V (l.symm n) x)))
      rw [← add, ← add, h, show l.symm n + r = r + l.symm n by abel, show -(r + l.symm n) + l.symm n = -r by abel]
    fits := {
      bij := l.bijective
      first := fun ε e => by
        have := (hasFDerivAt_iff_isLittleO_nhds_zero.mp d).def (div_pos e C0)
        obtain ⟨δ, δ0, h⟩ := Metric.eventually_nhds_iff.mp this
        refine ⟨δ / C, div_pos δ0 C0, fun a b s => ?_⟩
        rw [← map_sub] at s ⊢
        have small : ‖a - b‖ < δ := (hC _).trans_lt (by rwa [lt_div_iff₀ C0, mul_comm] at s)
        have k := h (y := a - b) (by rwa [dist_zero_right])
        rw [zero_add] at k
        rw [same none add, ln]
        have := (abs_norm_sub_norm_le (moved V Q (a - b) - moved V Q 0) (L (a - b))).trans k
        refine this.trans ?_
        have := mul_le_mul_of_nonneg_left (hC (a - b)) (div_pos e C0).le
        rw [ln] at this
        refine this.trans (le_of_eq ?_)
        field_simp
      small := fun ε e => by
        have c : ContinuousAt (fun n => ‖L n‖) 0 := L.continuous.norm.continuousAt
        obtain ⟨η, η0, h⟩ := Metric.continuousAt_iff.mp c ε e
        obtain ⟨δ, δ0, k⟩ := away η η0
        refine ⟨δ, δ0, fun a b s => ?_⟩
        rw [same none add] at s
        have := h (x := a - b) (by rw [dist_zero_right]; exact k _ s)
        rw [← map_sub, ln]
        rwa [map_zero, norm_zero, dist_zero_right, norm_norm] at this } }

#print axioms lengths
#print axioms made
end Handful
