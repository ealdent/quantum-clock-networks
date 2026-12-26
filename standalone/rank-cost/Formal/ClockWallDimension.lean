import Formal.ClockWallVariance
import Formal.ClockWallProfile

/-!
Classify the full ground subspace on a frustrated ring with arbitrary
local input fields. Its complex dimension is the greatest common divisor
of size and color count. No orbit has to be supplied as a boundary.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable {B : Type} [Fintype B] (F : Board (graph n) B) (h : Program.Field (ZMod n))
variable (e : (n:ZMod q) ≠ 0)

def zeroMap (q : ℕ) : Labels n q →ₗ[ℂ] Wave n q B where
  toFun g := history F h (repeatAt g)
  map_add' g r := by
    funext p a
    simp only [history,assemble,profile,repeatAt,Pi.add_apply,lift]
    split_ifs <;> ring
  map_smul' c g := by
    funext p a
    simp only [history,assemble,profile,repeatAt,Pi.smul_apply,smul_eq_mul,lift,
      RingHom.id_apply]
    split_ifs <;> ring

theorem distance_eq_zero (u v : Wave n q B) : sqDistance u v = 0 ↔ u = v := by
  rw [sqDistance,mass,sum_eq_zero_iff_of_nonneg (fun _ _ => positive _)]
  simp only [weight,sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _),
    Complex.normSq_eq_zero,sub_eq_zero,mem_univ,forall_const]
  exact ⟨fun k => funext fun p => funext (k p),by rintro rfl _ _; rfl⟩

include e

theorem factor_ge : 1 ≤ (baseRate (n.lcm q))⁻¹ :=
  cycle_factor _ (le_trans (by have := (Fact.out : 2 < n); omega : 6 ≤ 2*n) (twice e))

theorem whole_fit (u : Wave n q B) :
    sqDistance u (zeroMap F h q (means (beta h u))) ≤
      branchFactor n (baseRate (n.lcm q))⁻¹ * joint F h u :=
  fit F h e u _ (factor_ge e) (variance (beta h u))

theorem all_ground (u : Wave n q B) :
    joint F h u = 0 ↔ u ∈ LinearMap.range (zeroMap F h q) := by
  constructor
  · intro z
    have k := whole_fit F h e u
    rw [z,mul_zero] at k
    exact ⟨_,((distance_eq_zero _ _).mp (k.antisymm
      (sum_nonneg fun _ _ => positive _))).symm⟩
  rintro ⟨g,rfl⟩
  exact (history_energy F h e _).trans (stationary g)

omit [Fintype B] in
theorem zeroMap_injective : Function.Injective (zeroMap F h q) := by
  intro a b k
  have l := congrArg (beta h) k
  change beta h (history F h (repeatAt a)) = beta h (history F h (repeatAt b)) at l
  rw [recover_beta F h e,recover_beta F h e] at l
  funext i
  have t := congrFun l (orbits n q (i,0))
  rw [repeated_value,repeated_value] at t
  exact t

omit [Fintype B] in
theorem dimension :
    Module.finrank ℂ (LinearMap.range (zeroMap F h q)) = n.gcd q := by
  rw [LinearMap.finrank_range_of_inj (zeroMap_injective F h e),Module.finrank_pi,ZMod.card]

end ClockNetwork.Wall
