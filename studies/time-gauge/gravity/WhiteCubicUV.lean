import WhiteCubicBand
import WhiteCubicGround

/-! # An explicit ultraviolet bound for the third-grade ground correction

All frequencies needed are inside the ordinary cube [-6n,6n]³. The
estimate survives any subtraction invisible to all degree-three tests,
including cutoff-dependent vacuum and linear terms. -/
noncomputable section
namespace ADM.Quantum.HalfFock.WhiteCubic
open TorusSpace Filter Axis
open Oscillator (Layer)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1100000

namespace Fourier
open DensityCov.Momentum (Label cosine sine)
open Oscillator.Approx
open Classical
variable {n : ℕ}

open Response.Order Response.Order.Family Retarded

def packet (n : ℕ) : Space := ∑ x : Triad n, test x

theorem packet_norm (n : ℕ) : ‖packet n‖^2 = (n:ℝ)^6 / 2 := by
  have e : ⟪packet n,packet n⟫_ℂ = ∑ _x : Triad n, (1/2:ℂ) := by
    rw [packet,sum_inner]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inner_sum]
    simp only [test_pair,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),e,map_sum]
  simp
  ring

/-- Each one of the n⁶ mutually orthogonal tests has squared norm 1/2. -/
theorem packet_floor {ψ : Space} {d : ℂ} (he : ∀ x : Triad n, ⟪test x,ψ⟫_ℂ = d) :
    2*(n:ℝ)^6*‖d‖^2 ≤ ‖ψ‖^2 := by
  by_cases h : n = 0
  · simp [h]
  have e : ⟪packet n,ψ⟫_ℂ = (n:ℂ)^6*d := by
    rw [packet,sum_inner]
    simp only [he,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,Nat.cast_pow]
  have b := pow_le_pow_left₀ (norm_nonneg ⟪packet n,ψ⟫_ℂ) (norm_inner_le_norm (packet n) ψ) 2
  rw [e,norm_mul,norm_pow,Complex.norm_natCast,mul_pow,mul_pow,packet_norm] at b
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^6/2 by positivity)
  calc
    _ = ((n:ℝ)^6)^2 * ‖d‖^2 := by ring
    _ ≤ _ := b

theorem ultraviolet (a : R) (c : ℂ) {A : Projection} (hA : Covers A n)
    {u : Space} (hu : Invisible u) :
    2*(n:ℝ)^6 * ‖6*c*(avg a : ℂ)‖^2 ≤ ‖embed (projected A a c) - u‖^2 :=
  packet_floor (test_project a c hA hu)

def prefactor (B : Theory) (z : Q) : ℝ :=
  2 * ‖6 * cubicFactor B * (avg (nu z) : ℂ)‖^2

theorem prefactor_pos (B : Theory) (z : Q) (hm : 0 < B.m) (hb : B.b ≠ 0) :
    0 < prefactor B z := by
  have hn : 0 < avg (nu z) := avg_pos _ (Half.factor_pos z)
  have h : 6 * cubicFactor B * (avg (nu z) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (cubicFactor_ne B hm hb))
      (Complex.ofReal_ne_zero.mpr hn.ne')
  exact mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr h) _)

/-- Quantitative failure along the honest sequence of Fourier cutoffs. -/
theorem ground_floor (B : Theory) (z : Q) (n : ℕ) {u : Space} (hu : Invisible u) :
    prefactor B z * (n:ℝ)^6 ≤ ‖embed (groundCut B z (cube n)) - u‖^2 := by
  rw [prefactor,mul_right_comm]
  exact ultraviolet (nu z) (cubicFactor B) (cube_covers n) hu

theorem ground_diverges (B : Theory) (z : Q) (hm : 0 < B.m) (hb : B.b ≠ 0)
    (u : ℕ → Space) (hu : ∀ n, Invisible (u n)) :
    Tendsto (fun n => ‖embed (groundCut B z (cube n)) - u n‖^2) atTop atTop := by
  have p : Tendsto (fun n : ℕ => (n:ℝ)^6) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (6:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono (fun n => ground_floor B z n (hu n))
    (p.const_mul_atTop (prefactor_pos B z hm hb))

#print axioms packet_norm
#print axioms packet_floor
#print axioms ultraviolet
#print axioms prefactor_pos
#print axioms ground_floor
#print axioms ground_diverges
end Fourier
end ADM.Quantum.HalfFock.WhiteCubic
