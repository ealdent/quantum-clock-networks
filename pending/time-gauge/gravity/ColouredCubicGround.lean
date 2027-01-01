import ColouredCubicLocal
import ColouredCubicDynamics
import WhiteCubicGround

/-! # Applying the free-mode test to the actual ground cubic

The source below is the literal lifted correction evaluated after finite
Fourier colouring. The use of the translation-invariant massive free
dispersion and the forced time equation is an additional comparison
assumption, not a consequence of the ADM equations. -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000

open Response.Order Response.Order.Family Retarded MeasureTheory
variable {B : Theory}

def groundPoly (B : Theory) (z : Q) (n : ℕ) : P :=
  localPoly B.m 1 n (nu z) (cubicFactor B)

def coupling (B : Theory) (z : Q) := cubicFactor B * (avg (nu z):ℂ)

theorem coupling_ne (B : Theory) (z : Q) (hm : 0 < B.m) (hb : B.b ≠ 0) :
    coupling B z ≠ 0 := by
  have hn : 0 < avg (nu z) := avg_pos _ (Half.factor_pos z)
  exact mul_ne_zero (cubicFactor_ne B hm hb) (Complex.ofReal_ne_zero.mpr hn.ne')

theorem groundPoly_apply (S : Lifted B) (z : Q) (n : ℕ) (x : R) :
    (groundPoly B z n).val x = groundDelta S z (colour B.m 1 n x) :=
  (S.low_cubic z _).symm

theorem ground_read (B : Theory) (z : Q) (hm : 0 < B.m) (n : ℕ)
    {u : Space} (hu : Invisible u) (p : Pair) (hp : p ∈ band n) :
    ⟪ket p,embed (groundPoly B z n) - u⟫_ℂ = 6 * profile B.m 1 0 0 (coupling B z) p := by
  rw [inner_sub_right,invisible_ket hu,sub_zero]
  exact local_read hm 1 n (nu z) (cubicFactor B) p hp

/-- The square norm still diverges after one inverse sum of frequencies.
No assumption on Fourier components with nonzero total momentum is needed. -/
theorem ground_cutoff_diverges (B : Theory) (z : Q) (hm : 0 < B.m) (hb : B.b ≠ 0)
    {u ψ : ℕ → Space} (hu : ∀ n, Invisible (u n))
    (he : ∀ n, ∀ p ∈ band n, (energy B.m p:ℂ) * ⟪ket p,ψ n⟫_ℂ =
      ⟪ket p,embed (groundPoly B z n) - u n⟫_ℂ) :
    Tendsto (fun n => ‖ψ n‖^2) atTop atTop := by
  refine free_cutoff_diverges hm (coupling_ne B z hm hb) (fun n p hp => ?_)
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (energy_pos hm p).ne')
  rw [he n p hp,ground_read B z hm n (hu n) p hp,mul_left_comm]
  simpa only [zero_add] using congrArg (fun v : ℂ => 6*v) (profile_step hm 1 0 0 (coupling B z) p).symm

/-- Diagonal tests see the same source at every cutoff containing their
momenta, so take the first such cutoff for each test. -/
theorem no_ground_trajectory (B : Theory) (z : Q) (hm : 0 < B.m) (hb : B.b ≠ 0)
    {u v : ℝ} (huv : u < v) {w : ℕ → Space} (hw : ∀ n, Invisible (w n)) :
    ¬∃ ψ : ℝ → Space, IntervalIntegrable ψ volume u v ∧
      ∀ t ∈ Set.Ioo u v, ∀ p : Pair, HasDerivAt (fun r => Complex.I * ⟪ket p,ψ r⟫_ℂ)
        ((energy B.m p:ℂ) * ⟪ket p,ψ t⟫_ℂ +
          ⟪ket p,embed (groundPoly B z (shell p)) - w (shell p)⟫_ℂ) t := by
  rintro ⟨ψ,hψ,e⟩
  refine no_free_trajectory hm huv (coupling_ne B z hm hb) ⟨ψ,hψ,fun t ht p => ?_⟩
  rw [←ground_read B z hm (shell p) (hw _) p ((mem_band p _).mpr le_rfl)]
  exact e t ht p

#print axioms coupling_ne
#print axioms groundPoly_apply
#print axioms ground_read
#print axioms ground_cutoff_diverges
#print axioms no_ground_trajectory
end ADM.Quantum.HalfFock.ColouredCubic
