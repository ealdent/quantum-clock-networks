import Mathlib.Analysis.InnerProductSpace.Adjoint

/- Commutators with a square root. The expanding part of the universe moves with the
   root B of 1 + K, where K is the energy of the contents relative to the
   background. Everything needed about B follows from B² = 1 + K and from
   B being near 1. -/
namespace Bracket

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- The commutator. -/
def br (x y : R) : R := x * y - y * x

/-- If B is near 1, then Z is at most as large as BZ + ZB. -/
theorem half {B : R} (near : ‖B - 1‖ ≤ 1 / 2) (Z : R) : ‖Z‖ ≤ ‖B * Z + Z * B‖ := by
  have e : (2 : ℂ) • Z = (B * Z + Z * B) - ((B - 1) * Z + Z * (B - 1)) := by
    rw [two_smul]; noncomm_ring
  have n : ‖(2 : ℂ) • Z‖ = 2 * ‖Z‖ := by rw [norm_smul]; norm_num
  have h1 := norm_sub_le (B * Z + Z * B) ((B - 1) * Z + Z * (B - 1))
  have h2 := norm_add_le ((B - 1) * Z) (Z * (B - 1))
  have h3 := (norm_mul_le (B - 1) Z).trans (mul_le_mul_of_nonneg_right near (norm_nonneg Z))
  have h4 := (norm_mul_le Z (B - 1)).trans (mul_le_mul_of_nonneg_left near (norm_nonneg Z))
  rw [← e, n] at h1
  linarith

omit [NormedAlgebra ℂ R] in
theorem br_root {A B K : R} (sq : B * B = 1 + K) : br A K = B * br A B + br A B * B := by
  have : K = B * B - 1 := by rw [sq]; abel
  rw [this]; unfold br; noncomm_ring

/-- What does not commute with the root is bounded by what does not commute with K. -/
theorem first {A B K : R} (near : ‖B - 1‖ ≤ 1 / 2) (sq : B * B = 1 + K) : ‖br A B‖ ≤ ‖br A K‖ := by
  rw [br_root sq]; exact half near _

/-- The same for a commutator in a commutator. -/
theorem second {A B K : R} (near : ‖B - 1‖ ≤ 1 / 2) (sq : B * B = 1 + K) : ‖br B (br A B)‖ ≤ ‖br K (br A K)‖ := by
  have k : K = B * B - 1 := by rw [sq]; abel
  have h1 : B * br B (br A B) + br B (br A B) * B = br K (br A B) := by rw [k]; unfold br; noncomm_ring
  have h2 : B * br K (br A B) + br K (br A B) * B = br K (br A K) := by rw [br_root (A := A) sq, k]; unfold br; noncomm_ring
  calc _ ≤ _ := half near _
    _ = ‖br K (br A B)‖ := by rw [h1]
    _ ≤ _ := half near _
    _ = _ := by rw [h2]

/-- **The root against half of K.** The difference contains 1 - B, which acts on the state
    and is small there, and a commutator in a commutator. -/
theorem parts {A B K : R} (sq : B * B = 1 + K) :
    br A B - (1 / 2 : ℂ) • br A K = -(br A B * (B - 1)) - (1 / 2 : ℂ) • br B (br A B) := by
  rw [br_root sq, show br B (br A B) = B * br A B - br A B * B from rfl, mul_sub, mul_one]
  module

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- On a state, B - 1 is at most as large as K. -/
theorem on_state {B K : F →L[ℂ] F} (near : ‖B - 1‖ ≤ 1 / 2) (sq : B * B = 1 + K) (a : F) : ‖(B - 1) a‖ ≤ ‖K a‖ := by
  set v := (B - 1) a with hv
  have k : K = (B - 1) * (B - 1) + (B - 1) + (B - 1) := by
    have : K = B * B - 1 := by rw [sq]; abel
    rw [this]; noncomm_ring
  have e : K a = (B - 1) v + (2 : ℂ) • v := by rw [k, two_smul]; simp [hv, add_assoc]
  have h1 : ‖(2 : ℂ) • v‖ ≤ ‖K a‖ + ‖(B - 1) v‖ := by
    have : (2 : ℂ) • v = K a - (B - 1) v := by rw [e]; abel
    rw [this]; exact norm_sub_le _ _
  have n : ‖(2 : ℂ) • v‖ = 2 * ‖v‖ := by rw [norm_smul]; norm_num
  have h2 := ((B - 1).le_opNorm v).trans (mul_le_mul_of_nonneg_right near (norm_nonneg v))
  have := norm_nonneg v
  linarith

/-- **How far the root is from half of K, on a state.** -/
theorem bound {A B K : F →L[ℂ] F} (near : ‖B - 1‖ ≤ 1 / 2) (sq : B * B = 1 + K) (a : F) :
    ‖(br A B - (1 / 2 : ℂ) • br A K) a‖ ≤ ‖br A K‖ * ‖K a‖ + 1 / 2 * ‖br K (br A K)‖ * ‖a‖ := by
  rw [parts sq]
  have h1 : ‖(br A B * (B - 1)) a‖ ≤ ‖br A K‖ * ‖K a‖ :=
    ((br A B).le_opNorm _).trans (mul_le_mul (first near sq) (on_state near sq a) (norm_nonneg _) (norm_nonneg _))
  have h2 : ‖((1 / 2 : ℂ) • br B (br A B)) a‖ ≤ 1 / 2 * ‖br K (br A K)‖ * ‖a‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg a))
    rw [norm_smul]; norm_num
    exact second near sq
  calc _ ≤ ‖(br A B * (B - 1)) a‖ + ‖((1 / 2 : ℂ) • br B (br A B)) a‖ := by
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg]
    _ ≤ _ := add_le_add h1 h2

#print axioms half
#print axioms first
#print axioms second
#print axioms parts
#print axioms bound
end Bracket
