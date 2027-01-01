import SplitCovarianceBase

/-! # A single nonzero bounded intertwining test forces the pointwise weight law -/
noncomputable section
namespace ADM.Split.Finite.GNS
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Moment (V variance avg_strict)
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

namespace Coordinates
variable (φ : Coordinates) {p q : R}

/-- A necessary test weaker than having a unitary on the whole space. -/
def Active (p q : R) : Prop :=
  ∃ (A : K →L[ℂ] K) (x : K) (z : R → ℂ), A x ≠ 0 ∧
    (∀ f, ‖z f‖ = 1) ∧ ∀ f : R, A (T (p*f) x) = z f • T (q * φ.σ f) (A x)

def Lift (p q : R) : Prop :=
  ∃ U : K ≃ₗᵢ[ℂ] K, ∀ (f : R) (x : K), U (T (p*f) x) = T (q * φ.σ f) (U x)

theorem active_of_lift (h : φ.Lift p q) : φ.Active p q := by
  obtain ⟨U,hU⟩ := h
  refine ⟨U.toLinearIsometry.toContinuousLinearMap,η 0 (embed 1),fun _ => 1,?_,
    fun _ => norm_one,fun f => ?_⟩
  · intro hu
    have he : embed 1 = 0 :=
      (η 0).injective ((U.injective (show U (η 0 (embed 1)) = U 0 by rw [map_zero]; exact hu)).trans
        (map_zero _).symm)
    have hr := reference_unit
    rw [he,inner_zero_left] at hr
    exact zero_ne_one hr
  · rw [one_smul]
    exact hU _ _

theorem test_square {D : R} (h : ∀ a : R, avg (D * a^2) = 0) : D = 0 := by
  by_contra hn
  have he : D*(D+1)^2 - D*(D-1)^2 = D*D + D*D + D*D + D*D := by ring
  have ht := congrArg avg he
  simp only [map_sub,map_add,h] at ht
  linarith [avg_strict hn]

theorem weights (h : φ.Active p q) : q^2 = φ.J * φ.σ (p^2) := by
  obtain ⟨A,x,z,hx,hz,k⟩ := h
  apply sub_eq_zero.mp
  apply test_square
  intro a
  obtain ⟨f,rfl⟩ := φ.σ.surjective a
  have ht := φ.weight_test p q A hx z hz k f
  unfold variance at ht
  have he := mul_left_cancel₀ Moment.V_pos.ne' ht
  rw [←φ.change (p*f*(p*f)),map_mul φ.σ,map_mul φ.σ] at he
  rw [sub_mul,map_sub,map_pow φ.σ]
  rw [show q ^ 2 * φ.σ f ^ 2 = q * φ.σ f * (q * φ.σ f) by ring,
    show φ.J * φ.σ p ^ 2 * φ.σ f ^ 2 =
      φ.J * (φ.σ p * φ.σ f * (φ.σ p * φ.σ f)) by ring,
    he,sub_self]

end Coordinates

#print axioms Coordinates.active_of_lift
#print axioms Coordinates.test_square
#print axioms Coordinates.weights

end ADM.Split.Finite.GNS
