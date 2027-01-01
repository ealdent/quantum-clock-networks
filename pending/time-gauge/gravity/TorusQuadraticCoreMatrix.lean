import TorusQuadraticCoreMoment
import TorusQuadraticCorePrice

/-! Pass from exact scalar error to an estimate against arbitrary particle-capped bras. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

open AntiWick (basis basis_left basis_right)
open AntiWick.Infinite (AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass raised raised_sq raised_analyze_ae)
open ContinuousLinearMap (adjoint)
variable {x y : Space} {n N d : ℕ} {i j : AllMode} {μ : AllOcc}

open AntiWick.Infinite (operator_inner weak_integrable)
variable {m : ℕ}

theorem core_matrix_error (hm : Pair.Matched s β) (ρ : TorusQuantum.Width)
    (w : Window u a) (A : Finset Site) (t : ℝ) (hx : ParticleCap x m)
    (hy : ParticleCap y n) (hn : n+2 ≤ N) :
    ‖⟪x,(active β ρ w A 0 t).op y - (β.hbar:ℂ) • core s c A N t y⟫_ℂ‖ ≤
      (2 * (∑ i ∈ A, corePrice s c a i t) * β.hbar^2 * ((n:ℝ)+4)^2 * ‖y‖) * ‖x‖ := by
  have hp (i : Site) := (test_pair x hy i).1.const_mul (corePrice s c a i t * β.hbar^2)
  have hq := integrable_finset_sum A fun i _ => hp i
  let G := (active β ρ w A 0 t).toProbe
  have hg := weak_integrable G.value G.measurable G.bounded x y
  obtain ⟨hb,he⟩ := core_form s c A t hx hy hn
  rw [inner_sub_right,inner_smul_right,← he,← integral_const_mul,
      Probe.op,operator_inner,← integral_sub hg (hb.const_mul _)]
  refine (norm_integral_le_of_norm_le hq ?_).trans ?_
  · filter_upwards with z
    change ‖conj (analyze AllMode x z) * (G.value z:ℂ) * analyze AllMode y z -
      (β.hbar:ℂ) * ((bare s c A t z:ℂ) * overlap x y z)‖ ≤ _
    rw [show conj (analyze AllMode x z) * (G.value z:ℂ) * analyze AllMode y z =
        (G.value z:ℂ) * overlap x y z by unfold overlap; ring,
      ← mul_assoc,← sub_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,norm_mul,
      Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (active_error hm ρ w A t z) (norm_nonneg _)).trans_eq ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [integral_finset_sum A fun i _ => hp i]
  let q := 2 * (((n:ℝ)+4)^2 * ‖x‖ * ‖y‖)
  calc
    _ ≤ ∑ i ∈ A, corePrice s c a i t * β.hbar^2 * q := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (test_pair x hy i).2
        (mul_nonneg (corePrice_nn _ _ _ _ _) (sq_nonneg _))
    _ = _ := by rw [← Finset.sum_mul,← Finset.sum_mul]; unfold q; ring


theorem capped_test {v : Space} {C : ℝ}
    (hc : ∀ (m : ℕ) (x : Space), ParticleCap x m → ‖⟪x,v⟫_ℂ‖ ≤ C * ‖x‖) :
    ‖v‖ ≤ C := by
  let f (S : Finset AllOcc) := ∑ μ ∈ S, (basis AllMode).repr v μ • basis AllMode μ
  have ht : Tendsto f atTop (𝓝 v) := (basis AllMode).hasSum_repr v
  have he : ∀ S, ‖⟪f S,v⟫_ℂ‖ ≤ C * ‖f S‖ := by
    intro S
    apply hc (S.sup Multiset.card)
    intro ν hν
    by_contra h
    apply hν
    rw [← basis_left]
    unfold f
    rw [inner_sum]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    have hu : ν ≠ μ := by rintro rfl; exact h (Finset.le_sup (f:=Multiset.card) hμ)
    rw [inner_smul_right,orthonormal_iff_ite.mp (basis AllMode).orthonormal,if_neg hu,mul_zero]
  have hv := le_of_tendsto_of_tendsto' (ht.inner tendsto_const_nhds).norm (ht.norm.const_mul C) he
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq] at hv
  by_cases hz : v = 0
  · subst v
    have h1 := hc 0 (basis AllMode 0) (by
      intro μ hμ
      have hu : μ = 0 := by
        by_contra ha
        apply hμ
        rw [← basis_left,orthonormal_iff_ite.mp (basis AllMode).orthonormal,if_neg ha]
      rw [hu,Multiset.card_zero])
    simpa only [inner_zero_right,norm_zero,(basis AllMode).orthonormal.1,mul_one] using h1
  exact le_of_mul_le_mul_right hv (norm_pos_iff.mpr hz)

#print axioms core_matrix_error
#print axioms capped_test
end ADM.Quantum.Osgood.Quadratic
