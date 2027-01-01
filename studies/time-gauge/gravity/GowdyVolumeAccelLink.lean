import GowdyVolumeAccelKinetic

/-! # The acceleration matrix at one field displacement

The two coordinates here are configurations in field space. For the
second vector we project the displaced coordinate vector to the
physical cyclic subspace before taking the matrix element.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp VolumeGraph VolumeRotor Filter Real
open scoped Topology InnerProductSpace Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

variable {N m : ℕ} [NeZero N] [NeZero m] (δ η hbar : ℝ)
local notation "A" => lattice N m δ η hbar
local notation "x₀" => origin N m
local notation "v" => fixedOrigin N m δ η hbar

def point (c : Config N m) : fixed A :=
  (fixed A).orthogonalProjection (EuclideanSpace.single c 1)

theorem point_inner (c : Config N m) (u : fixed A) :
    ⟪point δ η hbar c,u⟫_ℂ = (u : Space N m) c := by
  rw [point,Submodule.inner_orthogonalProjection_eq_of_mem_right,EuclideanSpace.inner_single_left,
    map_one,one_mul]

theorem acceleration_zero (hm : 3 ≤ m) {c : Config N m} (hc : zeroQ c) (b : ℝ) :
    (numerator (physical A) b v : Space N m) c = 0 := by
  have he (d : Config N m) (h : ¬zeroQ d) :
      diagonal (potential δ η b) x₀ d = 0 := by rw [diagonal_apply,origin_zero h,mul_zero]
  rw [acceleration_origin,bracket_apply,PiLp.smul_apply,PiLp.sub_apply,
    P_vanish δ η hbar hc hm he,diagonal_apply,P_vanish δ η hbar hc hm (fun _ => origin_zero),
    mul_zero,sub_self,smul_zero]

theorem origin_diagonal (hm : 3 ≤ m) (b : ℝ) :
    mean (numerator (physical A) b) v = 0 := by
  have he : ⟪v,numerator (physical A) b v⟫_ℂ = 0 := by
    change ⟪x₀,(numerator (physical A) b v : Space N m)⟫_ℂ = 0
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : zeroQ c
    · rw [acceleration_zero δ η hbar hm hc,inner_zero_right]
    · rw [origin_zero hc,inner_zero_left]
  rw [mean,he,Complex.zero_re]

theorem origin_cross (hm : 3 ≤ m) {c : Config N m} (hc : zeroQ c) (i : ZMod N) (b : ℝ) :
    (⟪point δ η hbar (nextQ i c),numerator (physical A) b v⟫_ℂ).re =
      hbar/(2*δ) * (potential δ η b (nextQ i c) - potential δ η b c) := by
  have he (d : Config N m) (h : ¬zeroQ d) :
      diagonal (potential δ η b) x₀ d = 0 := by rw [diagonal_apply,origin_zero h,mul_zero]
  have hz : ∀ p q a : ℂ, Complex.I * (Complex.I * a * p - q * (Complex.I * a * 1)) =
      a * (q-p) := by
    intro p q a
    calc
      _ = (Complex.I*Complex.I) * (a * (p-q)) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [point_inner,acceleration_origin,bracket_apply,PiLp.smul_apply,PiLp.sub_apply,
    P_next δ η hbar hc hm i he,diagonal_apply,diagonal_apply,
    P_next δ η hbar hc hm i (fun _ => origin_zero),origin_one hc,mul_one,smul_eq_mul,
    hz,← Complex.ofReal_sub,← Complex.ofReal_mul,Complex.ofReal_re]


#print axioms point
#print axioms point_inner
#print axioms acceleration_zero
#print axioms origin_diagonal
#print axioms origin_cross
end ADM.Gowdy.VolumeAccel
