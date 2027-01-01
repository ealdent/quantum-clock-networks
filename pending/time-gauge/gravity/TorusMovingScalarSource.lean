import TorusMovingScalarBase
import TorusMovingRho

/-! # Uniform size, mean and arbitrary-test bounds for the moving scalar source -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler Finset
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball frame)
open TorusAtlas.Local (JointAt)
open TorusAtlas.Complementary (mid scalar_polar)
open TorusLapse (Cap)
open TorusStaticKin (reduce)
open LatticeChart (scalarEq)
open Real (exp)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c ε η δ C K A : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {Y : Vec R} {f : R}

namespace Scalar

theorem source_bounds (hA : 0 < A)
    (hρ : RhoPair u d z C η)
    (ha : |alpha c d.1| ≤ A)
    (hl : L (lower u d z) ≤ η * H1 (displacement d z))
    (hu : η ≤ 1) (he : (1+A)*η ≤ ε) :
    L (scalarD u d z) ≤ (1+A*C)*H2 (displacement d z) ∧
    |avg (scalarD u d z)| ≤ ε*H1 (displacement d z) ∧
    ∀ f, |avg (f * scalarD u d z)| ≤
      (1+A*C)*(L f + W (grad chart f))*H1 (displacement d z) := by
  have hx := Rho.h1 (displacement d z)
  have h0 := hl.trans (mul_le_of_le_one_left hx hu)
  have h2 : H1 (displacement d z) ≤ H2 (displacement d z) :=
    le_add_of_nonneg_right (J_nonneg _)
  rw [source_eq]
  refine ⟨?_,?_,?_⟩
  · refine (gauge_L_sub _ _).trans ?_
    rw [L_smul]
    exact (add_le_add (h0.trans h2) (mul_le_mul ha hρ.strong (L_nonneg _) hA.le)).trans_eq
      (by change _ + _ * (_ * H2 (displacement d z)) = _; ring)
  · rw [map_sub,map_smul,smul_eq_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have e : |avg (rho (u.core d)-rho (u.core z))| ≤ η * H1 (displacement d z) := hρ.mean
    exact (add_le_add ((L_mean _).trans hl)
      (mul_le_mul ha e (abs_nonneg _) hA.le)).trans
        ((show η * H1 (displacement d z) + A*(η*H1 (displacement d z)) =
          (1+A)*η*H1 (displacement d z) by ring).le.trans
            (mul_le_mul_of_nonneg_right he hx))
  intro f
  rw [mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have e : |avg (f*(rho (u.core d)-rho (u.core z)))| ≤
      C*(L f + W (grad chart f))*H1 (displacement d z) := hρ.weak f
  have hb := (L_cs f _).trans (mul_le_mul
    (le_add_of_nonneg_right (W_nonneg (grad chart f))) h0 (L_nonneg _)
    (add_nonneg (L_nonneg _) (W_nonneg _)))
  exact (add_le_add hb (mul_le_mul ha e (abs_nonneg _) hA.le)).trans_eq (by ring)

end Scalar

/-- A single constant works at all requested small mean tolerances. -/
theorem scalarD_near (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝 (diagonal s),
      L (scalarD u p.1 p.2) ≤ K*H2 (displacement p.1 p.2) ∧
      |avg (scalarD u p.1 p.2)| ≤ ε*H1 (displacement p.1 p.2) ∧
      ∀ f, |avg (f * scalarD u p.1 p.2)| ≤
        K*(L f + W (grad chart f))*H1 (displacement p.1 p.2) := by
  obtain ⟨C,hC,hρ⟩ := rho_bounds u
  obtain ⟨A,hA,ha⟩ := alpha_bound s c
  refine ⟨1+A*C,by positivity,?_⟩
  intro ε he
  let η := min 1 (ε/(1+A))
  have ht : 0 < η := by unfold η; positivity
  have hv : (1+A)*η ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 1+A)).mp (min_le_right _ _)
  obtain ⟨S,hS,hρ',_⟩ := hρ η ht
  have hb : ∀ᶠ p in 𝓝 (diagonal s), p.1 ∈ S ∧ p.2 ∈ S :=
    (show ∀ᶠ d in 𝓝 (center s), d ∈ S from hS).prod_nhds
      (show ∀ᶠ d in 𝓝 (center s), d ∈ S from hS)
  filter_upwards [hb,(continuous_fst.tendsto (diagonal s)).eventually ha,
    (Scalar.lower_factored u).small ht] with p hp hv' hl
  exact Scalar.source_bounds hA (hρ' _ hp.1 _ hp.2) hv' hl.1
    (min_le_left _ _) hv

#print axioms Scalar.source_bounds
#print axioms scalarD_near

end ADM.Quantum.Motion.Moving
